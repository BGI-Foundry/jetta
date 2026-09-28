package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Handle
import org.objectweb.asm.Label
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

open class FunctionEmitter(
    private val mv: LocalVariablesSorter,
    private val function: FunctionLike,
    private val isStatic: Boolean,
    private val className: String?,
    /**
     * Name of the module being compiled — the same string the entry's `__main` passes
     * to `JettaProgram.init`. Baked into bytecode at every `&self` reference so each
     * `match` call carries the name of its owner space, and the runtime registry can
     * resolve it without a thread-local "current" space.
     */
    private val moduleSpaceName: String,
    /**
     * Internal name of the class that owns this method and any sibling lambda body
     * methods. Used at indy lambda creation sites to reference the static lambda body.
     */
    private val enclosingClassInternalName: String,
    /**
     * Names of top-level functions that carry an explicit `(: f (-> …))` type declaration in
     * this module's space (phase D2.3). Such a function gets an eval-time type-check prologue
     * ([maybeEmitTypeCheckPrologue]); undeclared functions are left untouched so hot untyped code
     * (backchaining, symbolic interpreters) pays no per-call type-check cost.
     */
    private val declaredTypeNames: Set<String> = emptySet(),
    /**
     * Names whose `:` declaration is an arrow. A quoted application headed by one of them is an
     * INERT application — data with a declared shape — and is type-checked where it is built
     * ([maybeEmitInertTypeCheck]).
     */
    private val declaredArrowNames: Set<String> = emptySet(),
) {
    private val destructuredLocals = mutableMapOf<String, Int>()

    // Active only while emitting a scalar-Match branch body (and its nested if-arms). It
    // tells the `doReturn` path to coerce the value to the function return type before
    // returning (unwrap a Grounded to a primitive, or box a primitive into a Grounded).
    // Off elsewhere: other return sites (direct function bodies, typed lambda calls) already
    // leave a correctly-typed value, and coercing there would double-unwrap.
    private var scalarReturnCoercion = false

    // Whether this function's body actually touches the thread-local binding stack
    // (`Matcher`). If it doesn't, the per-call `Matcher.push()`/`pop()` frame is a pure
    // no-op — `push` adds an empty map and `pop` does `parent.putAll(emptyMap)` — so it
    // can be elided. This removes the per-call binding-stack overhead from purely
    // computational functions (e.g. compiled `fib`: primitive params, `if` + arithmetic +
    // self-recursion, no match/destructuring). See [usesMatcher] for the criterion.
    private val usesMatcher: Boolean = computeUsesMatcher()

    /**
     * The source term of a top-level `!`-run, or `null` for every other function: only
     * `__main_<k>` — one generated per `!`-form, see `Context.normalizeMainForCodegen` — is a run,
     * and its body IS the run's term.
     */
    private fun topLevelRunTerm(): String? {
        val name = (function as? FunctionDefinition)?.name ?: return null
        // "__main_" = FunctionRewriter.MAIN + "_", spelled out as the RUN_SEQ branch above does.
        if (!name.startsWith("__main_")) return null
        if (name.removePrefix("__main_").toIntOrNull() == null) return null
        return renderRunTerm(function.body)
    }

    /**
     * The term as a program would write it. Not `Atom.toString()`: an [Expression] appends its
     * inferred type, so the run `(println! (down 5))` renders as
     * `(println! (down 5):Int):Atom` — IR detail in a message meant to name the run that
     * overflowed.
     */
    private fun renderRunTerm(atom: Atom): String = when (atom) {
        is Expression -> atom.atoms.joinToString(" ", "(", ")") { renderRunTerm(it) }
        else -> atom.toString()
    }

    fun emit() {
        emitLineNumber(function)

        val runTerm = topLevelRunTerm()
        if (runTerm == null) {
            emitBody()
            mv.visitMaxs(maxStack, maxLocals)
            return
        }

        // A top-level run that exhausts the stack answers the reference's `(Error <run>
        // StackOverflow)` when the program asked for a `max-stack-depth`, instead of crashing;
        // `Errors.stackOverflow` hands the original error back when it did not, so a program
        // that never asked keeps today's report. Registered BEFORE the body's own catch-all
        // `Matcher` finally (ASM writes the table in call order), so a StackOverflowError reaches
        // this handler first. Zero instructions on the happy path — an exception-table entry —
        // and by the time the handler runs the stack is unwound to this one frame, which is what
        // makes it safe to allocate the term here at all.
        val tryStart = Label()
        val tryEnd = Label()
        val handler = Label()
        mv.visitTryCatchBlock(tryStart, tryEnd, handler, "java/lang/StackOverflowError")
        mv.visitLabel(tryStart)
        emitBody()
        mv.visitLabel(tryEnd)
        mv.visitLabel(handler)
        mv.visitLdcInsn(runTerm)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.ERRORS,
            "stackOverflow",
            "(Ljava/lang/StackOverflowError;Ljava/lang/String;)Ljava/lang/Throwable;",
            false,
        )
        mv.visitInsn(Opcodes.ATHROW)
        mv.visitMaxs(maxStack, maxLocals)
    }

    private fun emitBody() {
        if (!usesMatcher) {
            // No binding-stack interaction: emit the body directly, no push/pop, no
            // exception-safe finally (there is no frame to unwind). emitReturn also
            // skips its pop when usesMatcher is false.
            maybeEmitTypeCheckPrologue(mv)
            emitAtom(mv, function.body, null, true)
            return
        }

        val matcherType = RuntimeNames.MATCHER

        // Matcher.push()
        mv.visitMethodInsn(Opcodes.INVOKESTATIC, matcherType, "push", "()V", false)

        val tryStart = Label()
        val tryEnd = Label()
        val finallyHandler = Label()

        mv.visitTryCatchBlock(tryStart, tryEnd, finallyHandler, null)

        mv.visitLabel(tryStart)
        maybeEmitTypeCheckPrologue(mv)
        emitAtom(mv, function.body, null, true)
        mv.visitLabel(tryEnd)

        // finally handler: catch any throwable, call pop(), rethrow
        mv.visitLabel(finallyHandler)
        val exVar = mv.newLocal(Type.getObjectType("java/lang/Throwable"))
        mv.visitVarInsn(Opcodes.ASTORE, exVar)
        emitPop(mv)
        mv.visitVarInsn(Opcodes.ALOAD, exVar)
        mv.visitInsn(Opcodes.ATHROW)
    }

    /**
     * A function needs its `Matcher` frame iff its body reads or writes the binding stack.
     * Conservative — any doubt returns true (keep the frame). It touches the Matcher when:
     *  - it is multivalued (composes via `map?`/`flat-map?` → per-branch push/pop + BoundAtom);
     *  - it has an `Atom`-typed parameter (resolved via `Matcher.resolveBinding` in dispatch);
     *  - its body contains a `Match` (destructuring dispatch → resolveBinding / non-reduction
     *    fallback), a `match` space query, a multivalued call, or a lambda.
     * Lambdas (non-FunctionDefinition) always keep their frame — they run inside `simpleMap`/
     * `simpleFlatMap`, whose per-branch bindings we must not disturb.
     */
    private fun computeUsesMatcher(): Boolean {
        val fn = function as? FunctionDefinition ?: return true
        if (fn.isMultivalued()) return true
        if (fn.params.any { it.type == GroundedType.ATOM }) return true
        return bodyTouchesMatcher(fn.body)
    }

    private fun bodyTouchesMatcher(atom: Atom): Boolean = when (atom) {
        is Match -> true
        is Lambda -> true
        is Expression -> {
            if (atom.atoms.isEmpty()) false
            else if ((atom.atoms[0] as? Symbol)?.name == "match") true
            else if (atom.resolved?.isMultiValued == true) true
            else atom.atoms.any { bodyTouchesMatcher(it) }
        }
        else -> false
    }

    protected var maxStack = 0
    protected var maxLocals = function.params.size

    private fun emitLoadInt(value: Int) = emitLoadInt(mv, value)

    private fun emitLoadBoolean(value: Boolean) {
        when (value) {
            false -> mv.visitInsn(Opcodes.ICONST_0)
            true -> mv.visitInsn(Opcodes.ICONST_1)
        }
    }

    private fun emitLoad(mv: LocalVariablesSorter, atom: Atom) {
        when (atom) {
            is Grounded<*> -> {
                when (atom.value) {
                    is Int -> emitLoadInt(atom.value as Int)
                    is Long -> mv.visitLdcInsn(atom.value)
                    is Boolean -> emitLoadBoolean(atom.value as Boolean)
                    is Double -> mv.visitLdcInsn(atom.value)
                    is String -> mv.visitLdcInsn(atom.value)
                    else -> TODO("Not implemented yet " + atom.value)
                }
            }

            is Symbol -> {
                when {
                    // A MeTTa boolean literal is a grounded Bool, not a plain symbol. hyperon
                    // registers `True`/`False` as grounded-Bool tokens, and every comparison /
                    // `and` / `or` yields that same grounded Bool — so `(assertEqual (> 2 1)
                    // True)` holds and `(get-type True)` is Bool. Emit `Grounded<Boolean>` here
                    // (a value position) so a `True`/`False` VALUE has the same representation as
                    // a boolean-op result and structurally equals it. Pattern, condition and
                    // Bool-return positions never reach emitLoad: they intercept the symbol
                    // earlier (pushComparisonOperand, emitBooleanExpr, the Bool-return case)
                    // and use the primitive. (A user's own truth token like b3's `T` is NOT a
                    // boolean — `(get-type T)` is %Undefined% in hyperon — so it stays a Symbol.)
                    atom.name == "True" || atom.name == "False" -> {
                        emitLoadBoolean(atom.name == "True")
                        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
                    }
                    // &self materialises as the owner module's space name. The runtime's
                    // match/matchEval take this string as their leading argument and
                    // look up the corresponding Space via SpaceRegistry.
                    atom.name == Predefined.SELF -> mv.visitLdcInsn(moduleSpaceName)
                    // Any other &-prefixed symbol is a reference to a sub-space registered
                    // (or to-be-registered) under that literal name. The runtime registry
                    // returns an empty space for unknown names, so unresolved sub-space
                    // references produce empty match results rather than crashing.
                    atom.name.startsWith("&") -> mv.visitLdcInsn(atom.name)
                    else -> {
                        // Create a Symbol object at runtime for comparison
                        mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Symbol::class.java))
                        mv.visitInsn(Opcodes.DUP)
                        mv.visitLdcInsn(atom.name)
                        mv.visitInsn(Opcodes.ACONST_NULL)
                        emitLoadInt(mv, 2)
                        mv.visitInsn(Opcodes.ACONST_NULL)
                        mv.visitMethodInsn(
                            Opcodes.INVOKESPECIAL,
                            Type.getInternalName(Symbol::class.java),
                            "<init>",
                            "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                            false
                        )
                    }
                }
            }

            // A bare `Special` operator reaching a value/data position — e.g. `+` as the ATOM
            // argument of `(get-type +)`, quoted as data rather than applied. Materialize the
            // runtime `Special` object, mirroring the `Special` case in `emitQuote`.
            is Special -> {
                mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Special::class.java))
                mv.visitInsn(Opcodes.DUP)
                mv.visitLdcInsn(atom.value)
                mv.visitInsn(Opcodes.ACONST_NULL)
                emitLoadInt(mv, 2)
                mv.visitInsn(Opcodes.ACONST_NULL)
                mv.visitMethodInsn(
                    Opcodes.INVOKESPECIAL,
                    Type.getInternalName(Special::class.java),
                    "<init>",
                    "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                    false
                )
            }

            is ArrowType -> {
                // Same surface-form reification as in `emitQuote` — an arrow
                // type appearing as a direct value (e.g. RHS of `assertEqual`)
                // becomes the `(-> …)` Expression at runtime. Use `emitQuote`
                // (not the local recursive `emitLoad`) because Expressions
                // must be constructed via the quote machinery.
                emitQuote(mv, Expression(listOf(Special(Predefined.ARROW)) + atom.types))
            }

            else -> TODO("Not implemented yet $atom")
        }
    }

    protected fun emitLineNumber(atom: Atom) {
        atom.position?.let {
            val label = Label()
            mv.visitLabel(label)
            mv.visitLineNumber(it.start.line, label)
        }
    }

    protected fun emitAtom(
        mv: LocalVariablesSorter,
        atom: Atom,
        exit: Label?,
        doReturn: Boolean,
        needBoxing: Boolean = false
    ) {
        emitLineNumber(atom)
        // A bare `True`/`False` symbol RETURNED from a `Bool`-typed function must materialize as
        // the primitive boolean constant the descriptor's trailing `Z` expects — not the Symbol
        // object the generic atom path (emitLoad) would push, which the verifier rejects at
        // `ireturn` (a Symbol is not assignable to int). A MeTTa boolean is the bare symbol
        // True/False, and only a Bool RETURN slot demands the primitive — elsewhere True/False
        // stay Symbols (e.g. flowing into an Atom-typed sink like `(add-atom &kb (Green $x))`).
        // Multivalued Bool functions return a `List`, so exclude them (they take the ARETURN path).
        if (doReturn && atom is Symbol && (atom.name == "True" || atom.name == "False") &&
            function.returnType == GroundedType.BOOLEAN &&
            !((function as? FunctionDefinition)?.isMultivalued() ?: false)
        ) {
            emitLoadBoolean(atom.name == "True")
            emitReturn(mv)
            return
        }
        when (atom) {
            is Expression -> {
                // The empty tuple `()` is a value, not a call — it has no head to dispatch
                // on. Emit it as a runtime empty Expression (e.g. the else arm synthesized for
                // a 2-arg `(if cond then)`, or a bare `()` reached outside a quoted body).
                if (atom.atoms.isEmpty()) {
                    emitQuote(mv, atom)
                    if (doReturn) mv.visitInsn(Opcodes.ARETURN)
                    return
                }
                // A grounded operator short of its operands is a partial application, which is
                // DATA — the resolver already typed it Atom, and every operator branch below
                // destructures a fixed shape. Quote it, so it reaches the runtime intact and can
                // be completed by variable-head dispatch.
                if (atom.isMisappliedSpecial()) {
                    emitQuote(mv, atom)
                    if (doReturn) mv.visitInsn(Opcodes.ARETURN)
                    return
                }
                val func = atom.atoms[0]
                val arguments = atom.atoms.drop(1)

                when (func) {
                    is Special -> when (func.value) {
                        Predefined.PLUS, Predefined.TIMES, Predefined.MINUS ->
                            // operator-as-data: when the resolver stamped this arithmetic
                            // form inert ATOM (an operator tuple inside a data container like
                            // `(superpose (+ - *))`), it is DATA, not a computation — quote it
                            // like the other Special-headed data forms below. Genuine
                            // arithmetic always carries an INT/DOUBLE type, so this never
                            // suppresses a real `(+ …)`/`(* …)`/`(- …)` computation.
                            if (atom.type == GroundedType.ATOM) {
                                // D2.2 (tier i): a concrete non-numeric operand (String) makes this
                                // an eval-time type error — emit the inert `(Error <expr>
                                // (BadArgType pos Number <actual>))` atom for THIS instance instead
                                // of the inert operator tuple. Recomputed here (not carried from the
                                // resolver) so it stays identity-precise: an identical `(+ …)` inside
                                // quoted expected data is emitted verbatim by emitQuote, never
                                // reaching this arithmetic-dispatch branch.
                                val err = groundedArithmeticError(atom)
                                when {
                                    err != null -> emitQuote(mv, err)
                                    // A symbol operand may have a DECLARED type, and `:` facts live
                                    // in the space, so whether `(+ ln 2)` is merely unreduced or an
                                    // ill-typed application is only known at runtime — and depends
                                    // on the run's position relative to the declaration. Ask, and
                                    // fall back to the inert form. c1 has the same `(+ ln 2)` both
                                    // before `(: ln LN)` (unreduced) and after it (BadArgType).
                                    atom.atoms.drop(1).any { it is Symbol } ->
                                        emitInertArithmeticWithTypeCheck(mv, atom)

                                    else -> emitQuote(mv, atom)
                                }
                            } else emitArithmetics(mv, func, arguments, atom.type as GroundedType, doReturn)

                        Predefined.DIVIDE -> emitDivide(mv, arguments, doReturn)
                        Predefined.DIV -> emitDiv(mv, arguments, doReturn)
                        Predefined.MOD -> emitMod(mv, arguments, doReturn)

                        Predefined.IF -> emitIf(mv, arguments, exit, doReturn)
                        Predefined.RUN_SEQ -> {
                            // In __main, each argument is an independent top-level `!` run.
                            // Clear variable bindings between them so one run's bindings
                            // don't leak into the next (e.g. b4 (is (air dry)) → (is (air
                            // wet))). RUN_SEQ is also used for `let` desugaring inside
                            // ordinary functions — there bindings MUST persist, so only
                            // __main's top-level RUN_SEQ resets. ("__main" = FunctionRewriter.MAIN.)
                            val isMain = (function as? FunctionDefinition)?.name == "__main"
                            arguments.forEach {
                                if (isMain) {
                                    mv.visitMethodInsn(
                                        Opcodes.INVOKESTATIC,
                                        RuntimeNames.MATCHER,
                                        "clearAll", "()V", false
                                    )
                                }
                                emitAtom(mv, it, null, false)
                                if (isMain) emitRunResultErrorCheck(it)
                            }
                        }

                        Predefined.SEQ -> emitSeq(mv, arguments, atom.type!!)
                        Predefined.MAP_ -> emitCall(mv, Predefined.MAP_, arguments, atom.resolved)
                        Predefined.FLAT_MAP_ -> emitCall(mv, Predefined.FLAT_MAP_, arguments, atom.resolved)
                        Predefined.QUOTE -> emitQuote(mv, arguments[0])
                        Predefined.PATTERN -> {
                            // D3 increment C — `=`-as-reducible-head. A binary `(= a b)` in a
                            // VALUE position (e.g. the argument of `assertEqual`, NOT a top-level
                            // rule declaration — those are partitioned out by FunctionRewriter, and
                            // NOT a `get-type`/`match` operand — those are quoted by their own
                            // meta-Atom / `Match`-node paths) is dispatched through JettaCallSite so
                            // the reducer can rewrite it via reflective-style rules such as
                            // `(= (= $x $x) T)`, reducing its operands applicatively first. When no
                            // such rule exists the reducer returns `(= a b)` unchanged (its own
                            // normal form), so this is 0-regression for programs without one.
                            if (arguments.size == 2) {
                                emitExpressionHeadDispatchCall(mv, atom)
                            } else {
                                emitQuote(mv, atom)
                            }
                        }
                        Predefined.ANNOTATION,
                        Predefined.TYPE,
                        Predefined.ARROW -> {
                            // Data forms with a Special head reach codegen as inert
                            // values (see resolver counterpart). Emit as a quoted
                            // expression so the whole `(@ doc …)` /
                            // `(: … …)` / `(-> …)` lives as a runtime Expression atom.
                            emitQuote(mv, atom)
                        }
                        Predefined.COND_EQ, Predefined.COND_NEQ -> when {
                            // D2.4 (increment 1): the resolver stamps a `==`/`!=` node ATOM when its
                            // operands are a concrete numeric-vs-String mismatch (an eval-time type
                            // error). Emit the inert `(Error <expr> (BadArgType …))` VALUE for THIS
                            // instance — a reference, not a Bool — so it never reaches the
                            // integer-comparison path (which would VerifyError over a String
                            // operand). Recomputed here so it stays identity-precise (an identical
                            // `(== …)` inside quoted expected data is emitted verbatim by
                            // emitQuote, never reaching this branch). Falls through to the
                            // doReturn/exit epilogue.
                            atom.type == GroundedType.ATOM ->
                                emitQuote(mv, comparisonBadArgType(atom) ?: atom)

                            // An operand that is an unreducible arithmetic form may itself be an
                            // ill-typed application once a `:` declaration is in scope. Errors are
                            // absorbing, so surface it as the comparison's value instead of
                            // comparing a `(Error …)` atom against the other operand.
                            !doReturn && runtimeErrorableOperands(atom).isNotEmpty() -> {
                                emitComparisonWithArgErrorCheck(
                                    mv, atom, runtimeErrorableOperands(atom), exit
                                )
                                return
                            }

                            // D2.4 (increment 2): a structural comparison of two custom-typed
                            // operands in a typed program may be an eval-time BadArgType (types are
                            // `:` facts, so it is a RUNTIME check — `(== SocratesIsHuman
                            // SamIsMortal)` errors when their declared types don't unify). Only in a
                            // value/argument position (`!doReturn`), where the result is consumed as
                            // an Atom, so an `(Error …)` and a `Grounded<Bool>` are interchangeable
                            // — the bare-run/tail path keeps the primitive-Bool return unchanged.
                            !doReturn && needsRuntimeComparisonTypeCheck(atom.atoms.drop(1)) -> {
                                emitComparisonWithTypeCheck(mv, atom, exit)
                                return
                            }

                            else -> emitIf(
                                mv,
                                listOf(atom, Grounded(true), Grounded(false)),
                                exit,
                                doReturn
                            )
                        }

                        else -> if (func.isBooleanExpression()) {
                            // An order comparison the resolver stamped ATOM has an operand it
                            // cannot compute — `(> 4 (+ ln 2))`. It has no Bool value, so emit the
                            // whole form as data (hyperon leaves it unreduced). Comparing would
                            // also CCE: the inert operand is an Expression at runtime, not a
                            // Grounded number.
                            if (atom.type == GroundedType.ATOM) {
                                emitQuote(mv, atom)
                            } else {
                                emitIf(
                                    mv,
                                    listOf(atom, Grounded(true), Grounded(false)),
                                    exit,
                                    doReturn
                                )
                            }
                        } else TODO("func=$func")
                    }

                    is Symbol -> {
                        if (atom.resolved != null) {
                            // A state write is type-checked against the SURFACE application, before
                            // its arguments reduce — that is how hyperon's error term can echo
                            // `(change-state! (new-state 1) "S")` rather than the state the first
                            // argument evaluates to. The runtime check inside `change-state!`
                            // still covers what only the reduced values reveal.
                            if (isStateWrite(atom)) {
                                emitStateWriteWithTypeCheck(mv, atom, func.name, arguments)
                            } else {
                                emitCall(mv, func.name, arguments, atom.resolved)
                            }
                        } else {
                            // D2.4 (increment 4): an inert/undefined application whose argument is
                            // a statically-known grounded type error (`(f (+ 5 "S"))`, f declared
                            // but unruled) reduces to that inner error — hyperon's errors are
                            // absorbing: reducing the argument first surfaces the `(Error …)` as
                            // the whole application's value. Propagate the FIRST such argument
                            // error instead of quoting `(f (Error …))`.
                            val argErr = firstStaticArgError(atom)
                            if (argErr != null) {
                                emitQuote(mv, argErr)
                            } else {
                                // Unresolved symbol in function position — a data constructor like
                                // (Cons …), (Pair $x $y). Quote it, but in this applicative
                                // position evaluate any reducible call nested in its arguments
                                // (`(Cons (Bind $x (ev $e $env)) …)` stores the VALUE of
                                // `(ev …)`, not a thunk) — canonical MeTTa: a data constructor
                                // does not suppress reduction of its arguments.
                                emitQuote(mv, atom, evalCalls = true)
                            }
                        }
                    }

                    is Variable -> {
                        if (func.type is ArrowType) {
                            emitLambdaCall(mv, func, arguments)
                        } else {
                            // Variable head without a static ArrowType — could be a
                            // compiled lambda, could be a non-callable data atom, could
                            // be anything. Defer the decision to runtime via the
                            // JettaCallSite dispatcher.
                            emitDispatchCall(mv, func, arguments)
                        }
                    }

                    is Lambda -> emitInlineLambdaCall(mv, func, arguments)

                    else -> {
                        // D3 increment B — Expression-headed form `((h …) a …)`. Two shapes
                        // arrive here and they need opposite treatment:
                        //
                        //  * a CURRIED APPLICATION `(((curry +) 2) 3)` — the head is an
                        //    *unresolved* Expression (`curry`/`lambda` are defined as space
                        //    `(= …)` facts, never resolved to a compiled function). Dispatch it
                        //    through [JettaCallSite] so the unified reducer rewrites it by the
                        //    space rule (`(= (((curry $f) $x) $y) ($f $x $y))`) and finishes the
                        //    produced `(+ 2 3)` via the registry step (increment A).
                        //  * an EFFECT/DATA TUPLE `((add-atom …) (add-atom …))` — the head is a
                        //    *resolved* reducible call. Its element calls must be EVALUATED for
                        //    their side effects (the hide idiom, match templates), so keep the
                        //    old applicative-order quote path.
                        //
                        // The head's resolution status is the discriminator: `resolved == null`
                        // ⇒ curried application ⇒ dispatch; otherwise the effect/data path. A
                        // genuinely-inert unresolved tuple (`((stop ventilation) …)`) also takes
                        // the dispatch path but matches no rule/op and returns unchanged, so this
                        // stays 0-regression for inert data.
                        val headExpr = func as? Expression
                        if (headExpr != null) {
                            emitExpressionHeadDispatchCall(mv, atom)
                        } else {
                            emitQuote(mv, atom, evalCalls = true)
                        }
                    }
                }
            }

            is Variable -> {
                val slot = destructuredLocals[atom.name]
                if (slot != null) {
                    mv.visitVarInsn(Opcodes.ALOAD, slot)
                    // A destructured pattern variable is an Atom (Grounded) at runtime.
                    // When it is used as a primitive value (its inferred type is a
                    // grounded value type), unwrap the Grounded and unbox so arithmetic
                    // and primitive boxing see the raw primitive, not the Atom.
                    val t = atom.type
                    if (t is GroundedType && t.isGroundedValue()) {
                        unwrapGroundedToPrimitive(mv, t)
                    }
                } else {
                    val paramIndex = function.getParameterIndex(atom)
                    if (paramIndex >= 0) {
                        emitLoadVar(mv, atom, function.params, isStatic, className)
                    } else {
                        // True free variable — create a raw Variable for match unification, but
                        // resolve it against the live bindings first. This is a VALUE position
                        // (a quoted pattern's variables go through emitQuote/emitLoadVar
                        // instead), and by the time it is evaluated an earlier sub-expression may
                        // already have bound the name: e3's `(if (== (get-state (status (Goal
                        // $goal))) active) $goal …)` binds `$goal` while reducing the condition,
                        // and the then-branch must yield that value, not a free `$goal`. An
                        // unbound variable resolves to itself, so unification behaviour is
                        // unchanged.
                        emitNewVariable(mv, atom.name)
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            RuntimeNames.MATCHER,
                            "resolveBinding",
                            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                            false
                        )
                    }
                }
            }

            is Lambda -> {
                val capturedVariables = atom.capturedVariables()
                capturedVariables.forEach {
                    // Captured variables may come from destructured pattern bindings
                    // (e.g., $destr_0_1 from a match branch like `(= (f (And $a $b)) ...)`).
                    // These are stored as local variable slots in the enclosing match branch,
                    // not as formal function parameters. When a lambda created by the
                    // flat-map? rewrite references such a variable (because its source
                    // expression like `(f $destr_0_1)` ended up inside the lambda body),
                    // we must load it from the destructuredLocals map rather than from
                    // the function's parameter list.
                    val destrSlot = destructuredLocals[it.name]
                    if (destrSlot != null) {
                        mv.visitVarInsn(Opcodes.ALOAD, destrSlot)
                    } else {
                        emitLoadVar(mv, it, function.params, isStatic, className)
                    }
                }
                val invokedTypeDesc = buildString {
                    append('(')
                    capturedVariables.forEach { append(it.type!!.toJvmType()) }
                    append(")L").append(JETTA_FUNCTION_INTERNAL_NAME).append(';')
                }
                val implDesc = buildString {
                    append('(')
                    capturedVariables.forEach { append(it.type!!.toJvmType()) }
                    atom.params.forEach { append(it.type!!.toJvmType()) }
                    append(')')
                    append(atom.returnType!!.toJvmType())
                }
                mv.visitInvokeDynamicInsn(
                    "apply",
                    invokedTypeDesc,
                    LAMBDA_BOOTSTRAP_HANDLE,
                    Handle(
                        Opcodes.H_INVOKESTATIC,
                        enclosingClassInternalName,
                        atom.resolvedMethodName!!,
                        implDesc,
                        false,
                    ),
                )
            }

            is Match -> emitMatch(mv, atom)

            else -> {
                emitLoad(mv, atom)
            }
        }
        // A multivalued call already yields a `List` (a reference) on the stack at runtime,
        // regardless of its scalar element `type` (e.g. a barrier argument like
        // `(assertEqual (pick) 2)` where `pick` is `@multivalued -> Int` but its descriptor
        // returns List). Boxing it as that primitive would emit `Integer.valueOf(I)` over a
        // reference → VerifyError. Skip boxing for such calls — the List is already an Object.
        val isMultivaluedCall = (atom as? Expression)?.resolved?.isMultiValued == true
        if (needBoxing && !isMultivaluedCall) {
            // A Bool value boxed into an Object/Atom slot (a `println`/data argument, a lambda
            // arg) becomes a Grounded<Boolean> — the canonical MeTTa boolean that renders as
            // True/False and IS an Atom — not a raw java.lang.Boolean (lowercase, not an Atom).
            // Other primitives box to their wrapper as before. A `True`/`False` literal reaches
            // here already as a Grounded<Boolean> (type ATOM), so it is not double-wrapped.
            if (atom.type == GroundedType.BOOLEAN) wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
            else emitBoxingIfNeeded(atom.type!!)
        }
        if (doReturn) {
            coerceForReturn(atom)
            emitReturn(mv)
        } else {
            if (exit != null) {
                mv.visitJumpInsn(Opcodes.GOTO, exit)
            }
        }
    }

    /**
     * A grounded ARITHMETIC form that computes a scalar — `(+ 2 2)` inside `(ln (+ 2 2))`. Such a
     * form carries no `resolved` symbol (its head is a [Special], not a user function), so the
     * applicative-order branch of [emitQuote] used to miss it and quote it as a thunk, leaving
     * `(ln (+ 2 2))` where hyperon reduces the argument and yields `(ln 4)` (c1). The grounded-value
     * type is the discriminator: an arithmetic form over an unreducible operand is stamped `ATOM` by
     * the resolver and therefore stays inert here, as it must — `(> 4 (+ ln 2))` keeps its shape.
     */
    private fun isGroundedArithmetic(atom: Expression): Boolean {
        val head = atom.atoms.firstOrNull() as? Special ?: return false
        val type = atom.type
        if (head.value !in ARITHMETIC_OPS || type !is GroundedType || !type.isGroundedValue()) {
            return false
        }
        // Only when every operand is a grounded LITERAL (or nested arithmetic over such literals),
        // so the value is computable right here. An operand that is a variable or some other call
        // is deliberately excluded: `(stv (* $s (s-tv (TV $y))) …)` (c3) is a match TEMPLATE, and
        // forcing its `(* …)` hands the multiplication an unbound variable at runtime.
        return atom.atoms.drop(1).all { operand ->
            when (operand) {
                is Expression -> isGroundedArithmetic(operand)
                is Grounded<*> -> (operand.type as? GroundedType)?.isGroundedValue() == true
                else -> false
            }
        }
    }

    /**
     * Build [atom] as data on the stack, then type-check it if it is an inert application of a
     * name with a declared arrow (see [maybeEmitInertTypeCheck]).
     *
     * The check runs on the TERM AS QUOTED and never descends into it, and that is load-bearing
     * rather than an economy: the expected side of `assertEqualToResult` is quoted data that
     * legitimately contains the very term whose error is being asserted —
     * `((Error (Cons S (Cons Z Nil)) (BadArgType …)))` — one level below its own top. Checking
     * sub-terms would rewrite that into a doubly-wrapped error and break every such assertion,
     * which is the structural-replacement hazard D2.2 was bitten by.
     *
     * [typeCheck] turns the check off for a term built into a FULLY-INERT parameter slot, where
     * the point of the slot is that the callee reads the term as the program wrote it.
     */
    private fun emitQuote(
        mv: LocalVariablesSorter,
        atom: Atom,
        evalCalls: Boolean = false,
        typeCheck: Boolean = true,
    ) {
        emitQuoteTerm(mv, atom, evalCalls)
        if (typeCheck) maybeEmitInertTypeCheck(mv, atom)
    }

    /**
     * An inert application `(Cons S (Cons Z Nil))` has no `=` rule, hence no compiled function
     * and no [maybeEmitTypeCheckPrologue] — so nothing held it against `Cons`'s declared arrow
     * until here. Emitted only for a quoted Expression headed by a Symbol with an arrow
     * declaration; `JettaProgram.typeCheckInert` answers the `(Error …)` term when the
     * application is mistyped and the term itself otherwise, keeping the stack's `Expression`
     * type either way.
     */
    private fun maybeEmitInertTypeCheck(mv: LocalVariablesSorter, atom: Atom) {
        if (atom !is Expression) return
        val head = atom.atoms.firstOrNull() as? Symbol ?: return
        if (head.name !in declaredArrowNames) return
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "net/singularity/jetta/runtime/JettaProgram",
            "typeCheckInert",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Expression;)" +
                "Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
            false,
        )
    }

    /**
     * `(Error …)`-termination for one top-level `!`-run: duplicate the step's result and hand it to
     * [net.singularity.jetta.runtime.Errors.checkRunResult], which throws when the run answered an
     * error. The reference stops reading the script at that point (`MettaRunnerMode::TERMINATE`),
     * so the steps below it must not run, and a throw out of `__main` is what a compiled program
     * has instead of a runner loop to switch off.
     *
     * `DUP` rather than consume-and-return, so the stack keeps the step's own verified type: the
     * last step's value is what `__main` returns, and the earlier ones are left where they already
     * were (run-seq never popped them). Emitted only for a step whose value is a JVM REFERENCE —
     * a primitive or `void` result (`!(+ 1 2)`, a `Unit` step) can not be an error term, and
     * `DUP`ing a category-2 primitive would be wrong.
     */
    private fun emitRunResultErrorCheck(step: Atom) {
        val type = step.type
        val leavesReference = when (type) {
            null,
            GroundedType.INT, GroundedType.LONG,
            GroundedType.BOOLEAN, GroundedType.DOUBLE,
            GroundedType.UNIT -> false

            else -> true
        }
        if (!leavesReference) return
        mv.visitInsn(Opcodes.DUP)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.ERRORS,
            "checkRunResult",
            "(Ljava/lang/Object;)V",
            false,
        )
    }

    private fun emitQuoteTerm(mv: LocalVariablesSorter, atom: Atom, evalCalls: Boolean = false) {
        // A `(__force $x)` is never data, whatever the quoting context: it is the VALUE of a held
        // parameter, put there by the rewriter precisely because the position needs one — an `==`
        // operand quotes its Atom-typed sides, and quoting this call compared against the literal
        // `(__force …)`.
        if (atom is Expression && isForcedHeldParam(atom)) {
            emitAtom(mv, atom, null, false)
            return
        }
        // The compiler's own quote is never an atom of the program: nested in data it means its
        // content, as data. A source `(quote X)` reaches here wrapped in one (it keeps its
        // wrapper), and quoting that again — an inert argument of `get-type` — stored the
        // internal `Special` in the term, which no `:` fact names.
        if (atom is Expression && atom.atoms.size == 2 && atom.atoms[0] == PredefinedAtoms.QUOTE) {
            emitQuoteTerm(mv, atom.atoms[1])
            return
        }
        when (atom) {
            is Expression -> {
                mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Expression::class.java))
                mv.visitInsn(Opcodes.DUP)
                emitLoadInt(atom.atoms.size)
                val atomType = Type.getInternalName(Atom::class.java)
                val arr = mv.newLocal(Type.getObjectType("[$atomType"))
                mv.visitTypeInsn(Opcodes.ANEWARRAY, atomType)
                mv.visitVarInsn(Opcodes.ASTORE, arr)
                atom.atoms.forEachIndexed { index, sub ->
                    mv.visitVarInsn(Opcodes.ALOAD, arr)
                    emitLoadInt(index)
                    // Applicative order: in a value position (evalCalls), a reducible
                    // SCALAR call nested in the constructor is evaluated and its value
                    // stored — not quoted as a thunk. A multivalued call is left to the
                    // CanonicalForm lifting; genuinely inert data (and `quote`d content,
                    // evalCalls=false) is quoted as before.
                    val subType = sub.type
                    // An APPLIED lambda is a `let`, and a `let` in an applicative position is a
                    // value like any other call — evaluate it. Quoting it instead left the
                    // `JettaFunction` itself inside the data (`(unknown-head (let $y $x $y))` came
                    // out as `(unknown-head (<lambda> 5))` rather than `(unknown-head 5)`), and
                    // before the `Grounded` wrap in the `is Lambda` arm below it did not even get
                    // that far: storing a function into an `Atom[]` is an ArrayStoreException. A
                    // lambda whose body is a BAG stays quoted — a `List` is no more storable in an
                    // `Atom[]` than a function is, and lifting it is CanonicalForm's job.
                    val appliedLambdaResult = (sub as? Expression)?.atoms?.firstOrNull() as? Lambda
                    // An application whose head is a variable of ARROW type is a call too, even
                    // though nothing resolved it: the declaration `(: fmap-i (-> (-> $a $b) …))`
                    // is what says `($f $x)` applies a function. Quoting it left the application
                    // in the data — `(fmap-i (curry-a - 7) (Right 3))` answered
                    // `(Right ((curry-a - 7) 3))` instead of `(Right 4)` — while every other
                    // constructor argument was already being evaluated here. The head may hold a
                    // compiled lambda or an inert curried term; [emitLambdaCall] discriminates
                    // at run time, and a term nothing rewrites comes back inert, which is the
                    // quoted shape anyway.
                    val arrowHeadedCall = ((sub as? Expression)?.atoms?.firstOrNull() as? Variable)
                        ?.type is ArrowType
                    if (evalCalls && sub is Expression &&
                        ((sub.resolved != null && sub.resolved?.isMultiValued != true) ||
                            isGroundedArithmetic(sub) ||
                            arrowHeadedCall ||
                            (appliedLambdaResult != null && appliedLambdaResult.returnType !is SeqType))
                    ) {
                        emitAtom(mv, sub, null, false)
                        if (subType is GroundedType && subType.isGroundedValue()) {
                            wrapValueOnStackInGrounded(subType)
                        } else if (arrowHeadedCall) {
                            // The call's static type is the erased `Atom`, so what it leaves on the
                            // stack is an `Object` the compiler cannot narrow — a reduced arrow
                            // application answers with a boxed value as readily as with an Atom, and
                            // an `Atom[]` store of the former is an ArrayStoreException. Coerce at
                            // run time, as the `Any`-slot case above does.
                            mv.visitMethodInsn(
                                Opcodes.INVOKESTATIC,
                                "net/singularity/jetta/runtime/JettaProgram",
                                "asQuotedAtom",
                                "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                                false
                            )
                        }
                    } else {
                        emitQuoteTerm(mv, sub, evalCalls)
                    }
                    mv.visitInsn(Opcodes.AASTORE)
                }
                mv.visitVarInsn(Opcodes.ALOAD, arr)
                mv.visitInsn(Opcodes.ACONST_NULL) // type
                mv.visitInsn(Opcodes.ACONST_NULL) // resolved symbol
                emitLoadInt(6)
                mv.visitInsn(Opcodes.ACONST_NULL)
                mv.visitMethodInsn(
                    Opcodes.INVOKESPECIAL,
                    Type.getInternalName(Expression::class.java),
                    "<init>",
                    "([Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/ResolvedSymbol;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                    false
                )
            }
            is Symbol -> {
                mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Symbol::class.java))
                mv.visitInsn(Opcodes.DUP)
                mv.visitLdcInsn(atom.name)
                mv.visitInsn(Opcodes.ACONST_NULL)
                emitLoadInt(2)
                mv.visitInsn(Opcodes.ACONST_NULL)
                mv.visitMethodInsn(
                    Opcodes.INVOKESPECIAL,
                    Type.getInternalName(Symbol::class.java),
                    "<init>",
                    "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                    false
                )
            }

            is Special -> {
                mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Special::class.java))
                mv.visitInsn(Opcodes.DUP)
                mv.visitLdcInsn(atom.value)
                mv.visitInsn(Opcodes.ACONST_NULL)
                emitLoadInt(2)
                mv.visitInsn(Opcodes.ACONST_NULL)
                mv.visitMethodInsn(
                    Opcodes.INVOKESPECIAL,
                    Type.getInternalName(Special::class.java),
                    "<init>",
                    "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                    false
                )
            }

            is Grounded<*> -> {
                mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Grounded::class.java))
                mv.visitInsn(Opcodes.DUP)
                when (val value = atom.value) {
                    is Int -> {
                        emitLoadInt(value)
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            "java/lang/Integer",
                            "valueOf",
                            "(I)Ljava/lang/Integer;",
                            false
                        )
                    }
                    is Long -> {
                        mv.visitLdcInsn(value)
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            "java/lang/Long",
                            "valueOf",
                            "(J)Ljava/lang/Long;",
                            false
                        )
                    }
                    is Boolean -> {
                        if (value) {
                            mv.visitInsn(Opcodes.ICONST_1)
                        } else {
                            mv.visitInsn(Opcodes.ICONST_0)
                        }
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            "java/lang/Boolean",
                            "valueOf",
                            "(Z)Ljava/lang/Boolean;",
                            false
                        )
                    }
                    is Double -> {
                        mv.visitLdcInsn(value)
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            "java/lang/Double",
                            "valueOf",
                            "(D)Ljava/lang/Double;",
                            false
                        )
                    }
                    is String -> {
                        mv.visitLdcInsn(value)
                    }
                    else -> TODO("Not implemented yet grounded quote for $value")
                }
                mv.visitInsn(Opcodes.ACONST_NULL)
                emitLoadInt(2)
                mv.visitInsn(Opcodes.ACONST_NULL)
                mv.visitMethodInsn(
                    Opcodes.INVOKESPECIAL,
                    Type.getInternalName(Grounded::class.java),
                    "<init>",
                    "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                    false
                )
            }

            is Variable -> {
                val slot = destructuredLocals[atom.name]
                val param = function.params.find { it.name == atom.name }
                val paramType = param?.type
                if (slot != null) {
                    mv.visitVarInsn(Opcodes.ALOAD, slot)
                } else if (param != null && paramType is GroundedType && paramType.isGroundedValue()) {
                    // Capturing a primitive-valued parameter INTO quoted data: the
                    // quoted Expression is made of Atoms, but the param is compiled as a
                    // raw primitive (e.g. `int`). Load it by its REAL type (via the param
                    // node, whose type is correct — the in-quote occurrence is resolved
                    // only to Atom), box it, and wrap it in a Grounded so it is a valid
                    // Atom. This is what makes `(eval '(+ $x 1))` capture `$x`'s value.
                    mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Grounded::class.java))
                    mv.visitInsn(Opcodes.DUP)
                    emitLoadVar(mv, param, function.params, isStatic, className)
                    boxIfNeeded(mv, paramType)
                    mv.visitInsn(Opcodes.ACONST_NULL)
                    emitLoadInt(2)
                    mv.visitInsn(Opcodes.ACONST_NULL)
                    mv.visitMethodInsn(
                        Opcodes.INVOKESPECIAL,
                        Type.getInternalName(Grounded::class.java),
                        "<init>",
                        "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
                        false
                    )
                } else {
                    // Use emitLoadVar which handles function params, captured
                    // lambda fields, AND falls back to emitNewVariable for
                    // truly free pattern variables (when className == null).
                    emitLoadVar(mv, atom, function.params, isStatic, className)
                    if (paramType == GroundedType.ANY) {
                        // An `Any` parameter is an `Object` slot the compiler cannot narrow, and a
                        // quoted Expression holds `Atom[]` — so whatever it happens to carry must
                        // be coerced before it is stored. A space reference is the case that
                        // matters: it travels through a value position as a bare String (see
                        // JettaProgram.asQuotedAtom), and storing that raw was an
                        // ArrayStoreException as soon as the template was built — which is what
                        // the reference `add-atoms` / `add-reducts` hit.
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            "net/singularity/jetta/runtime/JettaProgram",
                            "asQuotedAtom",
                            "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                            false
                        )
                    }
                }
            }

            is Lambda -> {
                // A Lambda atom inside a quoted expression — typically reached
                // when an outer call's head is unresolved and the whole
                // expression gets quoted as data (e.g. e2's unresolved
                // `get-state`). At runtime the lambda creation yields a
                // `JettaFunction` value; embedding that into the quoted
                // expression keeps the call shape intact so the matcher / a
                // downstream reduction can still see it.
                emitAtom(mv, atom, null, false)
                // …but a quoted `Expression` holds `Atom[]`, and a `JettaFunction` is not an Atom,
                // so storing it raw threw `ArrayStoreException` the moment the quote was built —
                // `(unknown-head (let $y $x $y))` was enough, since a `let` IS an applied lambda.
                // `Grounded` is the wrapper for a value of any type (the same one `bind!` uses for
                // a space token), and it keeps the function reachable for a later application.
                wrapValueOnStackInGrounded(GroundedType.ANY)
            }

            is ArrowType -> {
                // Reify an arrow-type atom as the equivalent surface Expression
                // `(-> t1 t2 … return)`. The rewriter folds `(-> …)` literals
                // into [ArrowType] IR nodes (FunctionRewriter:339); reversing the
                // fold here keeps quoted/data positions structurally comparable
                // to whatever `(get-type …)` produces at runtime, without
                // needing a separate runtime ArrowType-construction path.
                emitQuote(mv, Expression(listOf(Special(Predefined.ARROW)) + atom.types))
            }

            else -> TODO("Not implemented yet $atom")
        }
    }

    /**
     * D2.3 eval-time `BadArgType` prologue for a `(: f (-> …))`-declared user function. Before any
     * clause is matched, reconstruct `(f arg…)` from the parameter slots (Atom args resolved to
     * their caller bindings — the same reconstruction the non-reduction fallback uses) and ask
     * [net.singularity.jetta.runtime.JettaProgram.typeCheckError]; if it returns a non-null
     * `(Error … (BadArgType …))` atom, return that immediately, so an ill-typed call errors instead
     * of reducing (`(Add S Z)` → error, not `S`). A null (well-typed, or a gradual/undeclared
     * argument) falls through to normal reduction.
     *
     * Gated to names in [declaredTypeNames] with all-`Atom` params and a scalar `Atom` return:
     *  - undeclared functions are skipped so hot untyped code (backchaining, symbolic interpreters)
     *    pays no per-call type-check cost;
     *  - a primitive/List return cannot hold an Error atom in its return slot, so those are skipped
     *    too (their eval-time errors are a later phase — multivalued needs a singleton-List wrap).
     *
     * …and skipped again when every parameter is declared LITERALLY as the meta-type `Atom`, because
     * then the check is a TAUTOLOGY: `TypeEngine.checkApp` `continue`s past a meta-`Atom` parameter
     * without even inferring the argument's type (an `Atom` parameter takes the TERM, so nothing
     * about the argument can make the call ill-typed), and its other exits answer `null` too. Note
     * the two conditions read alike but are not: `param.type == GroundedType.ATOM` is the JVM
     * REPRESENTATION, which `asType()` erases every unknown type to — `(: deriv (-> Atom Atom Atom))`
     * and `(: Add (-> Nat Nat Nat))` are both all-`ATOM`-represented, and only the first is the
     * meta-type. [FunctionDefinition.declaredAtomParams] carries the surface spelling for exactly
     * this reason. Measured on `bench/programs/diff.metta`, whose `deriv` is declared that way: the
     * prologue was 35% of the program's run time, proving nothing ~7·10⁶ times.
     */
    private fun maybeEmitTypeCheckPrologue(mv: LocalVariablesSorter) {
        val fn = function as? FunctionDefinition ?: return
        if (fn.name !in declaredTypeNames) return
        if (fn.isMultivalued() || fn.returnType != GroundedType.ATOM) return
        if (!fn.params.all { it.type == GroundedType.ATOM }) return
        if (fn.params.indices.all { it in fn.declaredAtomParams }) return

        mv.visitLdcInsn(fn.name)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "net/singularity/jetta/runtime/functions/JettaCallSite",
            "nonReduced",
            "(Ljava/lang/String;[Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
            false,
        )
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "net/singularity/jetta/runtime/JettaProgram",
            "typeCheckError",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
            false,
        )
        val cont = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, cont)
        // Non-null: the `(Error …)` atom is this call's only result — pop the Matcher frame and
        // return it (emitReturn ARETURNs it for the scalar-Atom return type).
        emitReturn(mv)
        mv.visitLabel(cont)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * D3 increment (a) — relational-dispatch prologue for the wildcard-swallow shape. A multivalued
     * function whose Match mixes a GUARDED clause (a constant like `(Mortal Socrates)`) with a
     * WILDCARD clause (`(Mortal $x)`) mis-handles a FREE-variable argument: the free var fails the
     * guard's equality and is swallowed by the wildcard, dropping the specific clause that would
     * UNIFY with it. Emit, at entry: `reduceRelationalIfFree(space, fn, args)` — which returns the
     * relational bag when an argument is a bare unbound Variable, else null to proceed with the
     * normal functional dispatch. On a non-null result, pop the entry frame (balance the push in
     * [emit]) and return it. The narrow shape trigger keeps purely-relational functions
     * (`(green $x)`, needing applicative arg reduction) and constant-only functions (which already
     * fall through to `reduceOrInert`) on their existing paths.
     */
    private fun maybeEmitRelationalPrologue(mv: LocalVariablesSorter, match: Match) {
        val funcName = (function as? FunctionDefinition)?.name ?: return
        val hasGuarded = match.branches.any { it.cond != null }
        val hasWildcard = match.branches.any { it.cond == null }
        if (!hasGuarded || !hasWildcard) return

        mv.visitLdcInsn(moduleSpaceName)
        mv.visitLdcInsn(funcName)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "net/singularity/jetta/runtime/functions/JettaCallSite",
            "reduceRelationalIfFree",
            "(Ljava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)Ljava/util/List;",
            false
        )
        val proceed = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, proceed)
        emitPop(mv) // balance the entry Matcher.push() before the early return
        mv.visitInsn(Opcodes.ARETURN)
        mv.visitLabel(proceed)
        mv.visitInsn(Opcodes.POP) // discard the null; fall through to functional dispatch
    }

    private fun emitMatch(mv: LocalVariablesSorter, match: Match) {
        // A Match whose clauses are provably mutually exclusive (FunctionRewriter did not
        // mark the function multivalued) has at most one matching branch, so it compiles to
        // a scalar dispatch — an if-else chain returning each branch value directly, with no
        // ArrayList and no map?/flat-map? composition. Deterministic destructuring functions
        // (ev/d/lookup) take this path and thus participate in plain arithmetic / deep
        // composition instead of dragging the List machinery.
        if ((function as? FunctionDefinition)?.isMultivalued() == false) {
            emitScalarMatch(mv, match)
            return
        }
        maybeEmitRelationalPrologue(mv, match)
        emitLineNumber(match)
        val returnType = match.returnType
            ?: match.branches.firstNotNullOfOrNull { it.body.type }
            ?: GroundedType.ATOM
        emitLoadInt(match.branches.size)
        mv.visitTypeInsn(Opcodes.NEW, "java/util/ArrayList")
        val resultVar = mv.newLocal(Type.getObjectType("java/util/ArrayList"))
        mv.visitInsn(Opcodes.DUP)
        mv.visitMethodInsn(Opcodes.INVOKESPECIAL, "java/util/ArrayList", "<init>", "()V", false)
        mv.visitTypeInsn(Opcodes.CHECKCAST, "java/util/List")
        mv.visitVarInsn(Opcodes.ASTORE, resultVar)

        // Non-reduction fallback bookkeeping. MeTTa semantics: reducing `(f a…)` is
        // the query `(= (f a…) $r)`; if NO clause head unifies, the expression does
        // not reduce and stays itself (its own normal form) — which is distinct from
        // "reduced to the empty result". We track a `matched` flag (OR over branches:
        // set when any guard passes, and always for an unconditional branch) and,
        // only if no branch matched, append the inert `(f a…)`. The flag — NOT
        // result.isEmpty() — is the correct trigger: an unconditional branch whose
        // body legitimately yields empty must not fall back. Emitted only when (a)
        // this is a named function and (b) some branch is guarded; an all-unconditional
        // Match always matches, so the flag and fallback would be dead code.
        // A visibility-guarded branch (sourceOrdinal >= 0) can also fail to match (rule hidden by
        // the run watermark), so it needs the matched-flag + inert fallback just like a cond guard
        // — otherwise a fully-guarded-out Match would return the empty bag instead of staying inert.
        val funcName = (function as? FunctionDefinition)?.name
        val matchedVar = if (funcName != null &&
            match.branches.any { it.cond != null || it.sourceOrdinal >= 0 }
        ) {
            val v = mv.newLocal(Type.BOOLEAN_TYPE)
            mv.visitInsn(Opcodes.ICONST_0)
            mv.visitVarInsn(Opcodes.ISTORE, v)
            v
        } else -1

        match.branches.forEach { branch -> emitMatchBranch(mv, branch, returnType, resultVar, matchedVar) }

        if (matchedVar >= 0) {
            val skip = Label()
            mv.visitVarInsn(Opcodes.ILOAD, matchedVar)
            mv.visitJumpInsn(Opcodes.IFNE, skip)
            emitNonReductionFallback(mv, funcName!!, resultVar)
            mv.visitLabel(skip)
        }

        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        emitPop(mv)
        mv.visitInsn(Opcodes.ARETURN)
    }

    /**
     * Scalar (single-valued) Match: an if-else chain over the branches, each returning its
     * body directly via the `doReturn` path (which coerces to the function return type and,
     * for an `if` body, fans out into a nested return-chain — no join, no List). The
     * counterpart to the multivalued [emitMatch] for functions FunctionRewriter proved
     * deterministic.
     */
    private fun emitScalarMatch(mv: LocalVariablesSorter, match: Match) {
        emitLineNumber(match)
        match.branches.forEach { branch -> emitScalarMatchBranch(mv, branch) }
        emitScalarNoMatchFallback(mv)
    }

    private fun emitScalarMatchBranch(mv: LocalVariablesSorter, branch: MatchBranch) {
        val elseLabel = Label()
        emitBranchGuard(mv, branch, elseLabel)
        val savedLocals = enterDestructuring(mv, branch)
        // doReturn=true: emitAtom coerces the value to the return type and emits the
        // return; an `if` body recurses per-arm (each arm coerces + returns), so a value-if
        // with heterogeneous arms never needs a join.
        val prev = scalarReturnCoercion
        scalarReturnCoercion = true
        emitAtom(mv, branch.body, null, doReturn = true)
        scalarReturnCoercion = prev
        restoreDestructuring(savedLocals)
        // elseLabel is a jump target when EITHER a cond guard OR a visibility guard was emitted.
        if (branch.cond != null || branch.sourceOrdinal >= 0) mv.visitLabel(elseLabel)
    }

    /**
     * No branch of a scalar Match matched. For a reference (Atom) return this is MeTTa's
     * non-reduction: the expression is its own normal form, so return the inert
     * `(funcName args…)` (an Expression IS an Atom). A primitive-typed function cannot
     * represent that inert form, so a non-matching input is a type error there — throw.
     */
    private fun emitScalarNoMatchFallback(mv: LocalVariablesSorter) {
        val returnType = function.returnType
        val funcName = (function as? FunctionDefinition)?.name
        if (funcName != null && !(returnType is GroundedType && returnType.isGroundedValue())) {
            mv.visitLdcInsn(funcName)
            emitParamArgsArray(mv)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                "net/singularity/jetta/runtime/functions/JettaCallSite",
                "nonReduced",
                "(Ljava/lang/String;[Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
                false
            )
            emitReturn(mv)
        } else {
            mv.visitTypeInsn(Opcodes.NEW, "java/lang/RuntimeException")
            mv.visitInsn(Opcodes.DUP)
            mv.visitLdcInsn("no matching clause for ${funcName ?: "<anonymous>"}")
            mv.visitMethodInsn(
                Opcodes.INVOKESPECIAL,
                "java/lang/RuntimeException",
                "<init>",
                "(Ljava/lang/String;)V",
                false
            )
            mv.visitInsn(Opcodes.ATHROW)
        }
    }

    /**
     * Build an `Object[]` of the current call's argument values from the parameter slots:
     * primitives loaded by their typed opcode and boxed, Atom params run through
     * `Matcher.resolveBinding` (so caller free variables appear as their bound values),
     * other references loaded raw. Shared by the non-reduction fallbacks.
     */
    private fun emitParamArgsArray(mv: LocalVariablesSorter) {
        val paramOffset = if (isStatic) 0 else 1
        emitLoadInt(function.params.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        function.params.forEachIndexed { i, param ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            val slot = i + paramOffset
            when (val t = param.type) {
                GroundedType.INT, GroundedType.BOOLEAN -> {
                    mv.visitVarInsn(Opcodes.ILOAD, slot); emitBoxingIfNeeded(t)
                }
                GroundedType.LONG -> { mv.visitVarInsn(Opcodes.LLOAD, slot); emitBoxingIfNeeded(t) }
                GroundedType.DOUBLE -> { mv.visitVarInsn(Opcodes.DLOAD, slot); emitBoxingIfNeeded(t) }
                GroundedType.ATOM -> {
                    mv.visitVarInsn(Opcodes.ALOAD, slot)
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC,
                        RuntimeNames.MATCHER,
                        "resolveBinding",
                        "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                        false
                    )
                }
                else -> mv.visitVarInsn(Opcodes.ALOAD, slot)
            }
            mv.visitInsn(Opcodes.AASTORE)
        }
    }

    /**
     * Non-reduction fallback for equality dispatch when no compiled clause head
     * matched (see [emitMatch]). Reconstructs `(funcName param0 param1 …)` from
     * the local slots — Atom params run through [Matcher.resolveBinding] so caller
     * free variables appear as their bound values; primitive params loaded with
     * their typed opcode and boxed — then hands it to
     * [net.singularity.jetta.runtime.functions.JettaCallSite.reduceOrInert]. That
     * tier-0 dynamic step tries a space `(= (funcName args…) $r)` unification first
     * (binding free-variable args the compiled `==`-path can't, e.g.
     * `(prevents (making $y) …)`), returning the FULL match bag, and falls back to
     * the inert `(funcName args…)` only when no rule unifies. The bag is `addAll`-ed
     * into the result list — each element a `BoundAtom` the enclosing
     * `flat-map?`/`map?` foliates per branch.
     */
    private fun emitNonReductionFallback(mv: LocalVariablesSorter, funcName: String, resultVar: Int) {
        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        mv.visitLdcInsn(moduleSpaceName)
        mv.visitLdcInsn(funcName)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "net/singularity/jetta/runtime/functions/JettaCallSite",
            "reduceOrInert",
            "(Ljava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)Ljava/util/List;",
            false
        )
        mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "addAll", "(Ljava/util/Collection;)Z", true)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * Emit a branch guard: resolve caller bindings on Atom params, evaluate the branch
     * condition, and jump to [elseLabel] if it fails. No-op for an unconditional branch.
     * Shared by the multivalued (List) and scalar Match code paths.
     */
    private fun emitBranchGuard(mv: LocalVariablesSorter, branch: MatchBranch, elseLabel: Label) {
        // Ordered-top-level reduction guard (step 2): skip this clause when its `=` rule is not
        // yet visible at the current run's watermark (declared below the running `!`-form). A
        // skipped branch falls through to the non-reduction fallback -> the expression stays inert
        // (hyperon interleaved semantics). Only emitted for rules preceded by a run (ordinal >= 0);
        // hot facts-then-runs code has ordinal == -1 and pays nothing. Runs BEFORE the cond guard
        // so a hidden rule never even evaluates its pattern. See JettaProgram.isRuleVisible.
        if (branch.sourceOrdinal >= 0) {
            mv.visitLdcInsn(branch.sourceOrdinal)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                "net/singularity/jetta/runtime/JettaProgram",
                "isRuleVisible",
                "(I)Z",
                false
            )
            mv.visitJumpInsn(Opcodes.IFEQ, elseLabel)
        }
        val cond = branch.cond ?: return
        emitLineNumber(cond)
        // Resolve bindings on parameters before evaluating conditions, so shared
        // Variables passed from callers have their bindings applied before matching.
        for (i in function.params.indices) {
            if (function.params[i].type != GroundedType.ATOM) continue
            val paramOffset = if (isStatic) 0 else 1
            mv.visitVarInsn(Opcodes.ALOAD, i + paramOffset)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.MATCHER,
                "resolveBinding",
                "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                false
            )
            mv.visitVarInsn(Opcodes.ASTORE, i + paramOffset)
        }
        val label = Label()
        emitBooleanExpr(mv, cond, label)
        mv.visitLabel(label)
        mv.visitInsn(Opcodes.ICONST_1)
        mv.visitJumpInsn(Opcodes.IF_ICMPNE, elseLabel)
    }

    /**
     * Extract this branch's destructured pattern bindings into fresh local slots and
     * register them in [destructuredLocals]. Returns the previous map so the caller can
     * restore it after the branch (via [restoreDestructuring]). Shared by both paths.
     */
    private fun enterDestructuring(mv: LocalVariablesSorter, branch: MatchBranch): Map<String, Int> {
        val savedLocals = destructuredLocals.toMap()
        for (binding in branch.destructuredBindings) {
            val localSlot = mv.newLocal(Type.getObjectType("net/singularity/jetta/compiler/frontend/ir/Atom"))
            val paramOffset = if (isStatic) 0 else 1
            mv.visitVarInsn(Opcodes.ALOAD, binding.paramIndex + paramOffset)
            for (pathIndex in binding.extractionPath) {
                mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
                mv.visitMethodInsn(
                    Opcodes.INVOKEVIRTUAL,
                    "net/singularity/jetta/compiler/frontend/ir/Expression",
                    "getAtoms",
                    "()Ljava/util/List;",
                    false
                )
                emitLoadInt(mv, pathIndex)
                mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "get", "(I)Ljava/lang/Object;", true)
                mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Atom")
            }
            mv.visitVarInsn(Opcodes.ASTORE, localSlot)
            destructuredLocals[binding.syntheticName] = localSlot
        }
        return savedLocals
    }

    private fun restoreDestructuring(savedLocals: Map<String, Int>) {
        destructuredLocals.clear()
        destructuredLocals.putAll(savedLocals)
    }

    private fun emitMatchBranch(mv: LocalVariablesSorter, branch: MatchBranch, resultType: Atom, resultVar: Int, matchedVar: Int) {
        val elseLabel = Label()
        emitBranchGuard(mv, branch, elseLabel)
        val savedLocals = enterDestructuring(mv, branch)

        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        emitAtom(mv, branch.body, null, false)

        // If the branch body produces a List (SeqType), flatten it into the result
        // using addAll instead of add. This handles match/flat-map branches that
        // return multiple results.
        if (branch.body.type is SeqType) {
            mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "addAll", "(Ljava/util/Collection;)Z", true)
        } else {
            val bodyType = branch.body.type
            if (resultType is GroundedType && resultType.isGroundedValue() &&
                !(bodyType is GroundedType && bodyType.isGroundedValue())
            ) {
                // The branch produced an Atom at runtime (e.g. the body is a destructured
                // pattern variable like `$n` in `(= (ev (Lit $n)) $n)`) but the result
                // bag holds a primitive value type. Unwrap the Grounded to its boxed
                // value rather than boxing the Atom reference as if it were a primitive.
                mv.visitTypeInsn(Opcodes.CHECKCAST, Type.getInternalName(Grounded::class.java))
                mv.visitMethodInsn(
                    Opcodes.INVOKEVIRTUAL,
                    Type.getInternalName(Grounded::class.java),
                    "getValue",
                    "()Ljava/lang/Object;",
                    false
                )
            } else {
                emitBoxingIfNeeded(resultType)
            }
            mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "add", "(Ljava/lang/Object;)Z", true)
        }
        mv.visitInsn(Opcodes.POP)

        if (matchedVar >= 0) {
            // Reached only when this branch's guard passed (guarded branch) or
            // unconditionally (no guard) — record that a clause head matched so the
            // non-reduction fallback in emitMatch is suppressed. Set regardless
            // of how many results the body produced (the flag tracks guard passage,
            // not result count).
            mv.visitInsn(Opcodes.ICONST_1)
            mv.visitVarInsn(Opcodes.ISTORE, matchedVar)
        }

        restoreDestructuring(savedLocals)

        // elseLabel is a jump target when EITHER a cond guard OR a visibility guard was emitted;
        // a hidden rule jumps here, leaving `matched` false so emitMatch emits the inert form.
        if (branch.cond != null || branch.sourceOrdinal >= 0) {
            mv.visitLabel(elseLabel)
        }
    }


    private fun emitSeq(mv: LocalVariablesSorter, arguments: List<Atom>, type: Atom) {
        emitLoadInt(arguments.size)
        val elementType = (type as SeqType).elementType
        val arr = mv.newLocal(Type.getObjectType("[${elementType.toJvmType(true)};"))
        mv.visitTypeInsn(Opcodes.ANEWARRAY, elementType.toJvmType(true).drop(1).dropLast(1))
        mv.visitVarInsn(Opcodes.ASTORE, arr)
        mv.visitVarInsn(Opcodes.ALOAD, arr)
        arguments.forEachIndexed { index, arg ->
            emitLoadInt(index)
            val argType = arg.type
            if (elementType is GroundedType && elementType.isGroundedValue() &&
                !(argType is GroundedType && argType.isGroundedValue())
            ) {
                // The list holds a primitive (grounded value) element type, but this arg is
                // an Atom at runtime — e.g. a destructured `$v` in a seq-wrapped scalar `if`
                // arm, whose type is Atom while the seq's element type comes from the other
                // (List) arm. Unwrap the Grounded to its raw value and re-box to the element
                // type so the singleton list is element-compatible with the other arm's List
                // (mirrors emitMatchBranch's scalar-result coercion). Without this the
                // consuming map?/flat-map? lambda unboxes the element and hits a
                // Grounded→Number ClassCastException.
                emitAtom(mv, arg, null, false)
                unwrapGroundedToPrimitive(mv, elementType)
                emitBoxingIfNeeded(elementType)
            } else {
                // Route the element load through emitAtom (not the raw emitLoad) so a
                // destructured-pattern local loads from its slot rather than being looked up
                // as a function parameter. Literals still take the `else -> emitLoad`
                // path; needBoxing boxes primitives / leaves Atom references untouched.
                emitAtom(mv, arg, null, false, needBoxing = true)
            }
            mv.visitInsn(Opcodes.AASTORE)
            mv.visitVarInsn(Opcodes.ALOAD, arr)
        }
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/util/Arrays",
            "asList",
            "([Ljava/lang/Object;)Ljava/util/List;",
            false
        )
    }

    /**
     * Emit a grounded VALUE arg wrapped in a `Grounded` Atom: `new Grounded(box(value))`.
     * Used when a primitive/String arg reaches an Atom-typed parameter (see [emitCall]) —
     * mirrors the capture-into-quote path so both produce the same runtime Atom shape.
     */
    private fun emitGroundedValueArg(mv: LocalVariablesSorter, arg: Atom, type: GroundedType) {
        mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Grounded::class.java))
        mv.visitInsn(Opcodes.DUP)
        emitAtom(mv, arg, null, false)
        emitBoxingIfNeeded(type)
        mv.visitInsn(Opcodes.ACONST_NULL)
        emitLoadInt(mv, 2)
        mv.visitInsn(Opcodes.ACONST_NULL)
        mv.visitMethodInsn(
            Opcodes.INVOKESPECIAL,
            Type.getInternalName(Grounded::class.java),
            "<init>",
            "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
            false
        )
    }

    /**
     * Coerce the value on the stack (a body / if-arm about to be returned) from its own
     * type to this function's declared/inferred return type — the partial-eval bridge
     * between the primitive and Grounded worlds. Only for scalar (non-multivalued)
     * functions; the multivalued path returns a List and handles its own element coercion.
     *
     *  - return primitive, body already that primitive → nothing (fast path).
     *  - return primitive, body Int / Double mismatch → numeric widen (Int→Double).
     *  - return primitive, body an Atom (a destructured `Grounded`) → unwrap to the raw
     *    primitive. Justified by the declared/inferred primitive return; the Grounded
     *    fallback below covers the cases where the return type stays Atom.
     *  - return reference (Atom), body a grounded VALUE → box + wrap in a Grounded (an Atom).
     *  - both references → nothing.
     */
    private fun coerceForReturn(atom: Atom) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        val bt = atom.type ?: return
        val rtIsValue = rt is GroundedType && rt.isGroundedValue()
        val btIsValue = bt is GroundedType && bt.isGroundedValue()
        // Whether the body actually left a REFERENCE on the stack — the real JVM shape, not the
        // node's resolved type. A lambda-call typed Any/Atom is unboxed to its arrow-return
        // primitive by emitLambdaCall, so the node type can lie (see [stackShapeType]).
        val stackIsRef = stackShapeType(atom)?.isGroundedValue() != true
        when {
            // BOX: a grounded VALUE on the stack where a reference (Atom) is returned — wrap
            // it in a Grounded. Safe generally (`bt` being a value implies a primitive is on
            // the stack): a scalar call's `int` result flowing into an Atom-returning map?/
            // flat-map? lambda, e.g. `(\dv. (ev dv))` over a multivalued `(d …)`.
            !rtIsValue && btIsValue -> wrapValueOnStackInGrounded(bt as GroundedType)
            // UNWRAP: a value is returned but the body left a reference on the stack (e.g.
            // `contains`'s else arm is a `let`-lambda typed Any → an Object). Coerce down to the
            // primitive: BOOLEAN through isTruthy — the reference may be the symbol True/False, a
            // Grounded<Boolean>, or a boxed Boolean — numeric types through a Grounded unwrap.
            // Gated on the REAL stack shape, not scalarReturnCoercion/node type, so it fires for
            // any function (not just scalar-Match bodies) yet never double-unwraps a call that
            // already left a raw primitive.
            rtIsValue && stackIsRef ->
                if (rt == GroundedType.BOOLEAN) {
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC, RuntimeNames.JETTA_PROGRAM,
                        "isTruthy", "(Ljava/lang/Object;)Z", false
                    )
                } else {
                    unwrapGroundedToPrimitive(mv, rt as GroundedType)
                }
            // Numeric widen: both are primitives on the stack (int→double). Only meaningful in
            // a scalar-Match body, where the branch bodies are known to leave a raw primitive.
            scalarReturnCoercion && rtIsValue && btIsValue ->
                if (bt == GroundedType.INT && rt == GroundedType.DOUBLE) mv.visitInsn(Opcodes.I2D)
            else -> { /* representations already match — return as-is */ }
        }
    }

    /** Box the primitive on top of the stack and wrap it in a `Grounded` (a valid Atom). */
    private fun wrapValueOnStackInGrounded(type: GroundedType) {
        emitBoxingIfNeeded(type)
        val tmp = mv.newLocal(Type.getObjectType("java/lang/Object"))
        mv.visitVarInsn(Opcodes.ASTORE, tmp)
        mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Grounded::class.java))
        mv.visitInsn(Opcodes.DUP)
        mv.visitVarInsn(Opcodes.ALOAD, tmp)
        mv.visitInsn(Opcodes.ACONST_NULL)
        emitLoadInt(mv, 2)
        mv.visitInsn(Opcodes.ACONST_NULL)
        mv.visitMethodInsn(
            Opcodes.INVOKESPECIAL,
            Type.getInternalName(Grounded::class.java),
            "<init>",
            "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
            false
        )
    }

    private fun emitBoxingIfNeeded(type: Atom) {
        val (owner, name, desc) = when (type) {
            GroundedType.INT -> Triple("java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;")
            GroundedType.BOOLEAN -> Triple("java/lang/Boolean", "valueOf", "(Z)Ljava/lang/Boolean;")
            GroundedType.DOUBLE -> Triple("java/lang/Double", "valueOf", "(D)Ljava/lang/Double;")
            GroundedType.LONG -> Triple("java/lang/Long", "valueOf", "(J)Ljava/lang/Long;")
            else -> return
        }
        mv.visitMethodInsn(Opcodes.INVOKESTATIC, owner, name, desc, false)
    }

    private fun emitCall(
        mv: LocalVariablesSorter,
        functionName: String,
        arguments: List<Atom>,
        resolved: ResolvedSymbol?
    ) {
        val (jvmSymbol, _) = resolved ?: throw UnresolvedSymbolError(functionName)
        if (resolved.alternatives.isNotEmpty()) {
            emitMultiOwnerCall(mv, jvmSymbol, resolved.alternatives, arguments)
            return
        }
        arguments.forEachIndexed { index, arg ->
            emitArgument(mv, jvmSymbol, index, arg)
        }
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            jvmSymbol.owner,
            jvmSymbol.name,
            jvmSymbol.descriptor,
            false
        )
        // If the called function returns void but we're inside a context that
        // needs a value on the stack (e.g., a lambda body), push null as a
        // placeholder so the stack isn't empty for areturn.
        if (jvmSymbol.descriptor.endsWith(")V")) {
            mv.visitInsn(Opcodes.ACONST_NULL)
        }
    }

    /** Emit argument [index] of a call to [jvmSymbol], coerced to that parameter's shape. */
    private fun emitArgument(
        mv: LocalVariablesSorter,
        jvmSymbol: JvmMethod,
        index: Int,
        arg: Atom,
    ) {
        val argType = arg.type
        if (jvmSymbol.isParameterBooleanType(index) && arg is Symbol &&
            (arg.name == "True" || arg.name == "False")
        ) {
            // A MeTTa boolean literal (`True`/`False`) passed to a `Bool` (primitive `Z`)
            // parameter — push the primitive constant, not the Symbol object, which the
            // verifier rejects at the INVOKESTATIC call against a `Z` parameter. Mirror of
            // the Bool-return case above; sibling to `pushComparisonOperand`'s literal path.
            emitLoadBoolean(arg.name == "True")
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression && isForcedHeldParam(arg)) {
            // `(__force $x)` over a parameter this function holds unevaluated, landing in a slot the
            // callee holds too: the callee wants the term, which is what `$x` already is. Quoting
            // the call instead would hand over the literal `(__force …)`.
            emitAtom(mv, arg.atoms[1], null, false)
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression) {
            // A FULLY-INERT Atom parameter (e.g. `get-type`): the argument must reach the
            // method un-reduced, so quote the whole term structurally (evalCalls=false ⇒ no
            // nested sub-call is evaluated). This is what makes `(get-type (Cons 0 (Cons 1
            // Nil)))` and `(get-type (drop (Cons 1 Nil)))` type-check the un-reduced
            // application; the plain-`emitAtom` path below would instead take the
            // `evalCalls=true` quote path and evaluate any `resolved != null` sub-application
            // (in d3 `Cons` is `resolved` via the `drop` rule, collapsing the term to `Nil`).
            //
            // And no inert TYPE CHECK on the way in: this slot exists so the callee sees the term
            // as written, while [maybeEmitInertTypeCheck] would hand it
            // `(Error <term> (BadArgType …))` instead whenever the term is mistyped — which is the
            // very question `get-type` is being asked. With the library linked, that error term
            // then had a type of its own, through stdlib's `(: Error (-> Atom Atom ErrorType))`
            // whose all-`Atom` arrow accepts anything, so `(get-type (Cons 5 (Cons "6" Nil)))`
            // answered `ErrorType` where the reference answers the empty set. Without the library
            // the same rewrite happened and `get-type` merely failed to type the error, so the
            // empty answer was luck.
            //
            // The reference holds both answers at once, and that is the point of this slot —
            // measured on `metta-repl` with NO `pragma!` anywhere: `!(Cons 5 (Cons "6" Nil))`
            // answers `(Error … (BadArgType 2 (List Number) (List String)))`, which is our own
            // output verbatim, while `!(get-type (Cons 5 (Cons "6" Nil)))` answers `[]`. The
            // eval-time check is unconditional there as it is here; `!(pragma! type-check auto)`
            // gates something else — an extra TOP-LEVEL pre-check that refuses to add an
            // all-error fact to the space and answers a run's errors without interpreting it.
            emitQuote(mv, arg, typeCheck = false)
        } else if (index in jvmSymbol.templateAtomParams && arg is Expression && isTemplate(arg)) {
            // A parameter a USER function declares literally `Atom`, handed a TEMPLATE — a term
            // carrying a variable nothing in scope binds, so there is no value to compute. Quote it
            // structurally, as for an inert builtin parameter. See `JvmMethod.templateAtomParams`
            // for why the same declaration does NOT suppress reduction of a computable argument:
            // `(: ift (-> Bool Atom %Undefined%))` over `(add-atom &kb (Green $x))` has to perform
            // the write, since JeTTa does not re-reduce a returned atom the way hyperon does.
            emitQuote(mv, arg)
        } else if (jvmSymbol.isParameterAtomType(index) && arg is Symbol && arg.name.startsWith("&")) {
            // A SPACE reference passed to a parameter the callee declares `Atom`. In a value
            // position a `&`-name is lowered to a bare String (`emitLoad`'s Symbol arm — the
            // convention every space-taking BUILTIN reads, since their space parameter is typed
            // `Object`). A user function is different: its descriptor says `Atom`, and `Atom` is an
            // INTERFACE, so the verifier does not reject the String — it travels in as one and
            // explodes further in, wherever something genuinely needs an Atom. The reference
            // `add-atoms` / `add-reducts` (`(: add-atoms (-> SpaceType Expression (->)))`, whose
            // body builds the template `(add-atom $space $b)`) died on exactly that with
            // `ArrayStoreException: java.lang.String` at the AASTORE into the template's `Atom[]`.
            //
            // So hand such a callee the Symbol form instead, which [resolveSpaceName] reads just as
            // happily. `&self` is resolved HERE to the owning module's space name, as the String
            // convention does — a `Symbol("&self")` would instead be re-resolved against whichever
            // program is running, which is not the module that wrote it.
            emitQuote(mv, Symbol(if (arg.name == Predefined.SELF) moduleSpaceName else arg.name))
        } else if (jvmSymbol.isParameterAtomType(index) && argType is GroundedType && argType.isGroundedValue()) {
                // A grounded VALUE reaching an `Atom`-typed parameter is evaluated, boxed and
                // wrapped in a `Grounded` — which IS an Atom, where a bare box (Integer) is not,
                // so the verifier needs the wrapper. Both a literal (`(apply inc 5)`) and a
                // computed application (`(g (+ 1 $x))`) take this path.
                //
                // A computed one used to be QUOTED here instead, on the grounds that hyperon's
                // meta-type `Atom` suppresses argument reduction. That reads the meta-ness off the
                // JVM DESCRIPTOR — and `FunctionRewriter.asType()` erases every type it does not
                // know to `Atom`, so the rule fired for `Number`, `Nat`, `Either`, … as well:
                // `(: g (-> Number Number))` was handed the un-reduced `(+ 1 2)` and its body's
                // `Grounded` unwrap threw (f1_imports :65, and in one file
                // `(: r (-> Number Number)) (= (r $x) (+ $x 100)) !(assertEqual (r (+ 1 2)) 103)`).
                // Reducing is right for every erased type and wrong only for a parameter the user
                // really declared `Atom` — and `get-type`, the one place inertness is load-bearing,
                // is already handled precisely above by [JvmMethod.inertAtomParams]. Recording
                // "declared literally Atom" as a fact of the DECLARATION, rather than inferring it
                // from the erased descriptor, is the fix that would serve both; until then this
            // side of the trade is the one that matches the reference interpreter more often.
            emitGroundedValueArg(mv, arg, argType)
        } else {
            emitAtom(mv, arg, null, false, jvmSymbol.doesParameterHaveAnyType(index))
            narrowArgumentToExpression(mv, jvmSymbol, index, argType)
            unwrapArgumentToPrimitive(mv, jvmSymbol, index, argType)
        }
    }

    /**
     * An `Atom`-typed argument reaching a PRIMITIVE parameter: a value that travelled as data —
     * `$it1` bound by the pattern of `(let ($x1 $it1) (iter-next $it) …)` — handed to
     * `(: iter-next (-> Int Atom))`. The descriptor wants an `int`; the stack holds the `Grounded`
     * wrapping it, and the class failed verification. Unwrapped the way an `Any` slot is read.
     */
    private fun unwrapArgumentToPrimitive(mv: LocalVariablesSorter, jvmSymbol: JvmMethod, index: Int, argType: Atom?) {
        if (argType != GroundedType.ATOM) return
        val primitive = when (jvmSymbol.descriptor.parseDescriptor()[index]) {
            "I" -> GroundedType.INT
            "J" -> GroundedType.LONG
            "D" -> GroundedType.DOUBLE
            "Z" -> GroundedType.BOOLEAN
            else -> return
        }
        unwrapReferenceToPrimitive(mv, primitive)
    }

    /** A `(__force $x)` that `FunctionRewriter.holdMetaParams` wrapped around a held parameter. */
    private fun isForcedHeldParam(arg: Expression): Boolean =
        arg.atoms.size == 2 && (arg.atoms[0] as? Symbol)?.name == Predefined.FORCE && arg.atoms[1] is Variable &&
            arg.resolved != null

    /**
     * An argument that is statically WIDER than an `Expression` parameter needs the cast the
     * verifier will not infer for us.
     *
     * The value on the stack really is an `Expression` at runtime — a destructured pattern
     * binding, a quoted term, an `Atom`-returning call — but its static type is the erased `Atom`
     * (or `Object`), and `INVOKESTATIC` against a `…/ir/Expression;` parameter is then rejected at
     * CLASS-LOAD time: nothing about it is recoverable later, the whole class fails verification.
     * That is what the reference `stdlib.metta` hit — `switch-internal`, declared
     * `(-> Atom Expression Atom)`, calls `(switch-minimal $atom $tail)` with the `$tail` it
     * destructured out of `(($pattern $template) $tail)`, which is an `Atom` local.
     *
     * Only the widening direction is bridged here, and only for `Expression`: the cast is a
     * statement that the value already has that type and the descriptor knows it better than the
     * inferred type does. A grounded VALUE (primitive or String) reaching the same parameter is a
     * genuine type error rather than an erasure artefact — `CHECKCAST` cannot rescue an `int` on
     * the stack — so it is left to fail as before, and a `SeqType` (a `List` of results) is a
     * different bridge entirely.
     */
    private fun narrowArgumentToExpression(
        mv: LocalVariablesSorter,
        jvmSymbol: JvmMethod,
        index: Int,
        argType: Atom?
    ) {
        if (!jvmSymbol.isParameterExpressionType(index)) return
        if (argType == GroundedType.EXPRESSION) return
        if (argType is SeqType) return
        if (argType is GroundedType && argType.isGroundedValue()) return
        mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
    }

    /**
     * A call whose name several visible modules define: invoke EVERY owner and collect the
     * results into one bag, which is how the reference interpreter answers a name carrying more
     * than one `(= …)` rule (f1_imports :114 — `dup` from two imported modules gives `(12 102)`).
     * The resolver only ever hands us owners that share [primary]'s descriptor and are scalar
     * (see `Context.visibleAlternativeOwners`), so one evaluation of the arguments serves them
     * all and each call contributes exactly one element.
     *
     * The arguments go into locals rather than being re-emitted per owner: they must be evaluated
     * ONCE, or an argument with an effect (`(dup (add-atom! …))`) would perform it N times.
     */
    private fun emitMultiOwnerCall(
        mv: LocalVariablesSorter,
        primary: JvmMethod,
        alternatives: List<JvmMethod>,
        arguments: List<Atom>,
    ) {
        val paramTypes = Type.getArgumentTypes(primary.descriptor)
        val argSlots = arguments.mapIndexed { index, arg ->
            emitArgument(mv, primary, index, arg)
            val type = paramTypes[index]
            val slot = mv.newLocal(type)
            mv.visitVarInsn(type.getOpcode(Opcodes.ISTORE), slot)
            slot to type
        }
        val owners = listOf(primary) + alternatives
        val returnType = Type.getReturnType(primary.descriptor)
        val bag = mv.newLocal(Type.getObjectType("[Ljava/lang/Object;"))
        emitLoadInt(owners.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        mv.visitVarInsn(Opcodes.ASTORE, bag)
        owners.forEachIndexed { index, owner ->
            mv.visitVarInsn(Opcodes.ALOAD, bag)
            emitLoadInt(index)
            argSlots.forEach { (slot, type) -> mv.visitVarInsn(type.getOpcode(Opcodes.ILOAD), slot) }
            mv.visitMethodInsn(Opcodes.INVOKESTATIC, owner.owner, owner.name, owner.descriptor, false)
            boxJvmPrimitive(returnType)
            mv.visitInsn(Opcodes.AASTORE)
        }
        mv.visitVarInsn(Opcodes.ALOAD, bag)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/util/Arrays",
            "asList",
            "([Ljava/lang/Object;)Ljava/util/List;",
            false
        )
    }

    /**
     * Box the primitive on top of the stack for storage in an `Object[]`, driven by the JVM
     * [type] rather than a MeTTa type (the sibling [emitBoxingIfNeeded] works off a
     * `GroundedType`). A reference is already storable and is left alone.
     */
    private fun boxJvmPrimitive(type: Type) {
        val (owner, desc) = when (type.sort) {
            Type.INT -> "java/lang/Integer" to "(I)Ljava/lang/Integer;"
            Type.BOOLEAN -> "java/lang/Boolean" to "(Z)Ljava/lang/Boolean;"
            Type.DOUBLE -> "java/lang/Double" to "(D)Ljava/lang/Double;"
            Type.LONG -> "java/lang/Long" to "(J)Ljava/lang/Long;"
            Type.FLOAT -> "java/lang/Float" to "(F)Ljava/lang/Float;"
            Type.CHAR -> "java/lang/Character" to "(C)Ljava/lang/Character;"
            Type.SHORT -> "java/lang/Short" to "(S)Ljava/lang/Short;"
            Type.BYTE -> "java/lang/Byte" to "(B)Ljava/lang/Byte;"
            else -> return
        }
        mv.visitMethodInsn(Opcodes.INVOKESTATIC, owner, "valueOf", desc, false)
    }

    /**
     * Inline lambda application: `((\\ params body) args)`. After [LetRewriter] +
     * [net.singularity.jetta.compiler.frontend.rewrite.LambdaRewriter], every `let`
     * desugars into this shape, so it shows up routinely. The Lambda head is itself
     * an atom — emitting it creates a `JettaFunction` instance at runtime (via the
     * indy lambda metafactory); the args are packed into an `Object[]`; then
     * `INVOKEINTERFACE JettaFunction.apply` invokes the body.
     */
    private fun emitInlineLambdaCall(mv: LocalVariablesSorter, lambda: Lambda, arguments: List<Atom>) {
        emitAtom(mv, lambda, null, false)
        emitLoadInt(arguments.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        arguments.forEachIndexed { i, arg ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            val argType = arg.type as? GroundedType
            val paramType = lambda.params.getOrNull(i)?.type
            if ((paramType == GroundedType.ATOM || paramType == GroundedType.EXPRESSION) &&
                argType != null && argType.isGroundedValue()
            ) {
                // A value bound to an `Atom` lambda parameter — `(let* (($X $N)) …)` over an `Int`
                // `$N` — must arrive as an Atom; a bare Integer failed the body's cast (iter).
                emitGroundedValueArg(mv, arg, argType)
            } else {
                emitAtom(mv, arg, null, false)
                boxIfNeeded(mv, argType)
            }
            mv.visitInsn(Opcodes.AASTORE)
        }
        mv.visitMethodInsn(
            Opcodes.INVOKEINTERFACE,
            JETTA_FUNCTION_INTERNAL_NAME,
            "apply",
            "([Ljava/lang/Object;)Ljava/lang/Object;",
            true,
        )
        val returnType = lambda.returnType as? GroundedType
        if (returnType != null) {
            unboxIfNeeded(mv, returnType)
        }
    }

    /**
     * Variable-headed application where the head has no static ArrowType.
     * Loads head + boxed-arg-array and dispatches through the JIT-eval bootstrap
     * (see [net.singularity.jetta.runtime.functions.JettaCallSite]). At runtime
     * the dispatcher invokes `JettaFunction.apply` if the head is a compiled
     * lambda; otherwise it builds an inert `(head args…)` Expression.
     */
    private fun emitDispatchCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val slot = destructuredLocals[variable.name]
        if (slot != null) {
            mv.visitVarInsn(Opcodes.ALOAD, slot)
        } else {
            emitLoadVar(mv, variable, function.params, isStatic, className)
        }
        emitLoadInt(arguments.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        arguments.forEachIndexed { i, arg ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            emitAtom(mv, arg, null, false)
            boxIfNeeded(mv, arg.type as? GroundedType)
            mv.visitInsn(Opcodes.AASTORE)
        }
        mv.visitInvokeDynamicInsn(
            "apply",
            "(Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;",
            CALL_SITE_BOOTSTRAP_HANDLE,
            // Static bootstrap arg: the space name to query for `(= …)` rules.
            moduleSpaceName,
        )
    }

    /**
     * Dispatch a `(head args…)` application whose head is not a statically-callable Symbol/
     * Variable slot — either an Expression head (a curried call such as `(((curry +) 2) 3)`) or
     * a Special-`=` head in a value position (the increment-C `=`-redex `(= a b)`). Mirrors
     * [emitDispatchCall] but pushes the head as a quoted Atom rather than loading a variable
     * slot: the head is quoted with `evalCalls = true` so any reducible scalar call nested in it
     * keeps its value-position semantics, args are packed and boxed exactly as for variable-head
     * dispatch, and the whole `(head args…)` is dispatched through the
     * [net.singularity.jetta.runtime.functions.JettaCallSite] bootstrap. At runtime the reducer
     * rewrites it via space `(= …)` rules (+ the registry / `=`-operand steps) or, if nothing
     * applies, returns it inert.
     */
    private fun emitExpressionHeadDispatchCall(mv: LocalVariablesSorter, atom: Expression) {
        val head = atom.atoms.first()
        val arguments = atom.atoms.drop(1)
        // A head that is a RESOLVED, single-valued call is EVALUATED, and its value becomes the
        // head of the dispatched application. Two things depend on it. Its side effects have to
        // run — `((add-atom …) (add-atom …))` is the hide idiom, and quoting the head instead
        // silently dropped that first write (the tuple came out `(2)`, not `(1 2)`). And its VALUE
        // is what makes the application a redex at all: `(= (is-socrates) (curry-a is Socrates))`
        // means `((is-socrates) Human)` can only match the curry rule once the head has become
        // `(curry-a is Socrates)`.
        //
        // Everything else — an unresolved head (`((curry +) 2)`, since curry/lambda live as space
        // `=` facts and are never compiled), or a multivalued one whose value is a bag no head
        // position can hold — is quoted as data, with `evalCalls` so a reducible scalar call nested
        // INSIDE it still keeps its value-position semantics.
        val headExpr = head as? Expression
        val headResolved = headExpr?.resolved
        if (headResolved != null && !headResolved.isMultiValued) {
            emitAtom(mv, head, null, false)
            boxIfNeeded(mv, head.type as? GroundedType)
        } else {
            emitQuote(mv, head, evalCalls = true)
        }
        emitLoadInt(arguments.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        arguments.forEachIndexed { i, arg ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            emitAtom(mv, arg, null, false)
            boxIfNeeded(mv, arg.type as? GroundedType)
            mv.visitInsn(Opcodes.AASTORE)
        }
        mv.visitInvokeDynamicInsn(
            "apply",
            "(Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;",
            CALL_SITE_BOOTSTRAP_HANDLE,
            // Static bootstrap arg: the space name to query for `(= …)` rules.
            moduleSpaceName,
        )
    }

    /**
     * Variable-headed application whose head carries a declared [ArrowType].
     *
     * The declaration promises a function, so the fast path is a direct `JettaFunction.apply`. It
     * is only a promise: `JettaFunction` is an INTERFACE, and the verifier does not check interface
     * types (it treats them as `Object`), so a value that is not a function reaches an arrow-typed
     * slot unchallenged and only explodes here — `IncompatibleClassChangeError: Expression does not
     * implement JettaFunction`. That is not a broken program but ordinary MeTTa:
     * `(: fmap (-> (-> $a $b) ($F $a) ($F $b)))` declares an arrow parameter and
     * `(fmap (curry-a + 2) (Something 5))` passes a curried TERM, because `curry-a` lives as a
     * space `(= …)` fact and never becomes a compiled lambda — its partial application is an inert
     * Expression.
     *
     * So the head is discriminated at runtime: a real `JettaFunction` takes the interface call,
     * anything else goes through the [net.singularity.jetta.runtime.functions.JettaCallSite]
     * dispatcher, which rewrites `(head args…)` by the space rules — the same treatment a head with
     * no static arrow already gets in [emitDispatchCall]. Routing EVERY arrow-typed head
     * through the dispatcher instead is not equivalent and was measured: it loses the 13
     * genuine-lambda cases in `LambdaTest`/`HigherOrderPredicateTest`, whose heads are compiled
     * lambdas the dispatcher cannot reproduce.
     *
     * The arms need no reconciling: `JettaFunction`'s SAM returns `Object` and so does the
     * dispatcher, so both leave the same boxed shape and share the one trailing unbox to the
     * arrow's declared return type.
     */
    private fun emitLambdaCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val index = function.getParameterIndex(variable)
        if (index < 0) throw IllegalArgumentException(variable.toString())
        val arrowType = variable.type as ArrowType
        // Pack arguments into Object[] for the JettaFunction SAM — once, into a local, since both
        // arms consume the same array and generating it per arm would duplicate the argument code.
        emitLoadInt(arguments.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        arguments.forEachIndexed { i, arg ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            emitAtom(mv, arg, null, false)
            boxIfNeeded(mv, arg.type as? GroundedType)
            mv.visitInsn(Opcodes.AASTORE)
        }
        val argsSlot = mv.newLocal(Type.getObjectType("[Ljava/lang/Object;"))
        mv.visitVarInsn(Opcodes.ASTORE, argsSlot)

        val dispatch = Label()
        val done = Label()
        mv.visitVarInsn(Opcodes.ALOAD, index)
        mv.visitInsn(Opcodes.DUP)
        mv.visitTypeInsn(Opcodes.INSTANCEOF, arrowType.getJvmInterfaceName())
        mv.visitJumpInsn(Opcodes.IFEQ, dispatch)
        mv.visitVarInsn(Opcodes.ALOAD, argsSlot)
        mv.visitMethodInsn(
            Opcodes.INVOKEINTERFACE,
            arrowType.getJvmInterfaceName(),
            "apply",
            arrowType.getApplyJvmPlainDescriptor(),
            true
        )
        mv.visitJumpInsn(Opcodes.GOTO, done)
        mv.visitLabel(dispatch)
        mv.visitVarInsn(Opcodes.ALOAD, argsSlot)
        mv.visitInvokeDynamicInsn(
            "apply",
            "(Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;",
            CALL_SITE_BOOTSTRAP_HANDLE,
            // Static bootstrap arg: the space name to query for `(= …)` rules.
            moduleSpaceName,
        )
        mv.visitLabel(done)
        val returnType = arrowType.types.last() as? GroundedType
        if (returnType != null) {
            unboxIfNeeded(mv, returnType)
        }
    }

    private fun emitReturn(mv: MethodVisitor) {
        // Only balance the entry push when this function actually established a frame.
        if (usesMatcher) {
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.MATCHER,
                "pop",
                "()V",
                false
            )
        }
        if (function is FunctionDefinition && function.isMultivalued()) {
            mv.visitInsn(Opcodes.ARETURN)
            return
        }
        when (function.returnType) {
            GroundedType.INT, GroundedType.BOOLEAN -> mv.visitInsn(Opcodes.IRETURN)
            GroundedType.LONG -> mv.visitInsn(Opcodes.LRETURN)
            GroundedType.DOUBLE -> mv.visitInsn(Opcodes.DRETURN)
            GroundedType.UNIT -> mv.visitInsn(Opcodes.RETURN)
            // All reference-typed returns share ARETURN. Lambdas returning
            // lambdas (ArrowType return — common in higher-order code like
            // d2_higherfunc's `curry`) end up here.
            GroundedType.EXPRESSION -> {
                narrowReturnToExpression(mv)
                mv.visitInsn(Opcodes.ARETURN)
            }
            GroundedType.ATOM,
            GroundedType.LIST,
            GroundedType.STRING,
            GroundedType.SPACE,
            GroundedType.ANY,
            GroundedType.NOTHING,
            is SeqType,
            is ArrowType -> mv.visitInsn(Opcodes.ARETURN)
            else -> TODO("type=${function.returnType} of $function")
        }
    }

    /**
     * The return-side twin of [narrowArgumentToExpression]: a body whose static type is the erased
     * `Atom` (or `Any`, or nothing at all) under a declared `Expression` return needs the cast
     * `ARETURN` will not infer, or the method fails verification and takes its whole class with it.
     *
     * The reference `stdlib.metta` redefines `cdr-atom` as `(: cdr-atom (-> Expression Expression))`
     * over `decons-atom` + `unify`, and that body resolves to `Atom` — the value really is an
     * Expression, only the inferred type is the top. As on the argument side, a grounded VALUE
     * (primitive or String) is a genuine mismatch rather than an erasure artefact and is left to
     * fail, and a `SeqType` body belongs to the multivalued path that already returned above.
     */
    private fun narrowReturnToExpression(mv: MethodVisitor) {
        val bodyType = function.body.type
        if (bodyType == GroundedType.EXPRESSION) return
        if (bodyType is SeqType) return
        if (bodyType is GroundedType && bodyType.isGroundedValue()) return
        mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
    }

    private fun containsVariable(atom: Atom): Boolean = when (atom) {
        is Variable -> true
        is Expression -> atom.atoms.any { containsVariable(it) }
        else -> false
    }

    /**
     * Whether [atom] is a `(quote X)` form. Such a term is not a pattern to match against — it is a
     * request to take `X` as DATA, which [emitAtom] honours by peeling the quote. See the
     * comparison branch in [emitBooleanExpr], where treating one as a pattern made
     * `(== (quote $a) (quote $b))` compare the left side's VALUE with the right side's literal
     * `(quote …)` term, and so answer False for every input.
     *
     * Only the compiler's own quote (the `Special`) is peeled. A `quote` SYMBOL is the source-level
     * constructor, kept as data — so a rule pattern `(quote $atom)` is a pattern like any other.
     */
    private fun isQuoteForm(atom: Atom): Boolean {
        val head = (atom as? Expression)?.atoms?.firstOrNull() ?: return false
        return (head as? Special)?.value == Predefined.QUOTE
    }

    /**
     * Whether [atom] is a TEMPLATE at this call site: it mentions a variable that nothing here binds
     * — not a parameter of the enclosing function, not a destructured local — so no value for it
     * exists and the term cannot be computed. Mirrors the rule `JettaJit.eval` applies to an atom it
     * is asked to run, and it is what separates the reference `filter-atom`'s `(> $v 1)` (free `$v`,
     * a template) from `(add-atom &kb (Green $x))` under a `match` (bound `$x`, computable).
     */
    private fun isTemplate(atom: Atom): Boolean = when (atom) {
        is Variable ->
            destructuredLocals[atom.name] == null && function.params.none { it.name == atom.name }
        is Expression -> atom.atoms.any { isTemplate(it) }
        else -> false
    }

    /**
     * The primitive type a comparison should operate on, or null for a reference
     * (symbol/structural) comparison. If either operand is statically a primitive
     * (Int/Double/Boolean) the comparison is numeric/primitive, and the OTHER operand —
     * an `Atom` at runtime, e.g. a destructured `Grounded` number — is unwrapped to that
     * primitive (see [coerceComparisonOperand]). Matches hyperon: `(== $k 0)` compares
     * grounded values, not object identity.
     */
    private fun numericCompareType(left: Atom, right: Atom): GroundedType? = when {
        // An operand that stays UNREDUCED is an `Expression` at runtime, never a grounded number,
        // so no numeric opcode can consume it — `(== 4 (+ ln 2))` must compare structurally and
        // yield False (c1), not cast an Expression to Grounded. Distinct from an Atom-typed CALL
        // (`(== (foo) 5)`), which does hold a grounded number at runtime and keeps the numeric path.
        isInertArithmetic(left) || isInertArithmetic(right) -> null
        left.type == GroundedType.DOUBLE || right.type == GroundedType.DOUBLE -> GroundedType.DOUBLE
        left.type == GroundedType.INT || right.type == GroundedType.INT -> GroundedType.INT
        left.type == GroundedType.BOOLEAN || right.type == GroundedType.BOOLEAN -> GroundedType.BOOLEAN
        else -> null
    }

    /** An arithmetic form the resolver could not compute (an unreducible operand), so it is data:
     *  arithmetic head, `ATOM` type and no resolved callee. Counterpart of [isGroundedArithmetic]. */
    private fun isInertArithmetic(atom: Atom): Boolean =
        atom is Expression && atom.type == GroundedType.ATOM && atom.resolved == null &&
            (atom.atoms.firstOrNull() as? Special)?.value in ARITHMETIC_OPS

    /**
     * Arguments of [atom] that may turn out to be an `(Error … (BadArgType …))` at run time: an
     * unreducible arithmetic form with a SYMBOL operand, whose verdict depends on a `:` declaration
     * in the space and therefore on the run's position (see
     * [emitInertArithmeticWithTypeCheck]).
     */
    private fun runtimeErrorableOperands(atom: Expression): List<Expression> =
        atom.atoms.drop(1).filterIsInstance<Expression>().filter { operand ->
            isInertArithmetic(operand) && operand.atoms.drop(1).any { it is Symbol }
        }

    /**
     * Whether an ORDERING comparison (`<`/`>`/`<=`/`>=`) should emit DOUBLE opcodes.
     * True when either operand is statically DOUBLE, OR when NEITHER is a statically-known
     * primitive (both `Atom`, e.g. `min`'s `$a`/`$b` bound to destructured `Grounded`
     * numbers): at runtime the values are grounded numbers, and `Number.doubleValue()` reads
     * an `Int` or a `Double` alike, so comparing as `double` is exact for both. Comparing
     * such operands as `int` (the old fall-through) truncated a `Double` to 0 — `(< 0.8 0.9)`
     * became `0 < 0` = false, so `min` always returned its second argument (c3). Statically
     * INT/BOOLEAN operands keep integer opcodes. Only for ordering: `==`/`!=` on two `Atom`s
     * is a STRUCTURAL comparison, handled separately.
     */
    private fun orderingUsesDouble(left: Atom, right: Atom): Boolean =
        numericCompareType(left, right).let { it == null || it == GroundedType.DOUBLE }

    /** If [actual] is a reference (Atom/Any) but a primitive [target] is required for the
     *  comparison, coerce it. For a BOOLEAN target the reference may be the *symbol* True/False
     *  (a MeTTa boolean is a Symbol, not a Grounded<Boolean>) — e.g. `(== (croaks $x) True)`
     *  where croaks yields the symbol True — so route through the runtime isTruthy, which
     *  accepts a Symbol or a Grounded. Numeric targets unwrap the Grounded and unbox. */
    private fun coerceComparisonOperand(mv: MethodVisitor, actual: Atom?, target: GroundedType) {
        if (actual == GroundedType.ATOM || actual == GroundedType.ANY) {
            if (target == GroundedType.BOOLEAN) {
                mv.visitMethodInsn(
                    Opcodes.INVOKESTATIC,
                    RuntimeNames.JETTA_PROGRAM,
                    "isTruthy",
                    "(Ljava/lang/Object;)Z",
                    false
                )
            } else if (actual == GroundedType.ANY) {
                // An `Any` (Object) slot may hold a bare box as well as a `Grounded` — see
                // [unwrapReferenceToPrimitive]. `(: f (-> Number Number))` erases its parameter to
                // Object, and `(< $x 0)` used to cast it straight to `Grounded` (f1_moduleA :13).
                unwrapReferenceToPrimitive(mv, target)
            } else {
                unwrapGroundedToPrimitive(mv, target)
            }
        }
    }

    /**
     * The [GroundedType] `emitAtom(operand, doReturn=false)` actually leaves on the JVM
     * stack — which is NOT always `operand.type`. A call whose head is a Variable carrying an
     * `ArrowType` is emitted by [emitLambdaCall], which unboxes the result to the arrow's
     * *return* type; an inline `((\ …) …)` is emitted by [emitInlineLambdaCall], which
     * unboxes to the Lambda's `returnType`. In both cases the call *node's* own resolved type
     * can be `Any`/`Atom` (a reference) while the value on the stack is a raw primitive.
     *
     * The condition/comparison sites need this to decide re-boxing: guessing the stack shape
     * from `operand.type` (the node type) disagrees with what the producer emitted, so a
     * `Bool`-returning `($cond $x)` under an `Any` node was unboxed to `int` and then handed to
     * `isTruthy(Object)` unboxed → VerifyError. This is the single authoritative mirror of the
     * value-shaping in [emitAtom]'s Expression dispatch (see :237-327).
     */
    private fun stackShapeType(operand: Atom): GroundedType? {
        if (operand is Expression) {
            // A MULTIVALUED call leaves a `List` — a reference — whatever its scalar element
            // type says. The node keeps that element type (`is-space` is `@multivalued` but
            // declared `(-> Atom Bool)`), so reading the node type here would claim a raw
            // `boolean` is on the stack and skip the coercion the consumer needs. Same reality
            // the boxing guard in [emitAtom] already accounts for.
            if (operand.resolved?.isMultiValued == true) return GroundedType.LIST
            val head = operand.atoms.firstOrNull()
            if (head is Variable && head.type is ArrowType)
                return (head.type as ArrowType).types.last() as? GroundedType
            if (head is Lambda) return head.returnType as? GroundedType
        }
        return operand.type as? GroundedType
    }

    private fun emitBooleanExpr(mv: LocalVariablesSorter, expr: Atom, exit: Label) {
        emitLineNumber(expr)
        // Push one operand of a primitive comparison onto the stack. A MeTTa boolean is the
        // bare symbol `True`/`False` (not a `Grounded<Boolean>`), so when it appears as a
        // literal operand of a BOOLEAN comparison — e.g. the `True` in a rule LHS
        // `(= (ift True $then) …)`, lowered to `(== $param True)` — load the primitive
        // constant directly. Otherwise it would go through emitAtom (pushing a Symbol)
        // + coerceComparisonOperand, which unwraps it as a Grounded and CHECKCASTs on a
        // Symbol at runtime (ClassCastException).
        fun pushComparisonOperand(operand: Atom, elemType: GroundedType) {
            if (elemType == GroundedType.BOOLEAN && operand is Symbol &&
                (operand.name == "True" || operand.name == "False")
            ) {
                emitLoadBoolean(operand.name == "True")
                return
            }
            val label = Label()
            emitAtom(mv, operand, label, false)
            mv.visitLabel(label)
            coerceComparisonOperand(mv, stackShapeType(operand), elemType)
        }

        // Reduce a VALUE operand (a Variable/Symbol/Grounded/call — anything that is not a
        // comparison or logical sub-expression) to the primitive boolean the surrounding
        // IF_ICMP expects. A MeTTa boolean is the bare symbol True/False (an Atom), most often
        // produced by a user function — e.g. `(and $__var0 $__var1)` in a rewritten
        // conjunction, where each var holds the *symbol* True a multivalued croaks/eat_flies
        // returned. Route through the runtime isTruthy, which accepts the True/False symbol, a
        // Grounded<Boolean>, or a boxed primitive. Leaves the int 0/1 on the stack and falls
        // through to the caller's `exit` label (placed immediately after, like the comparison
        // paths' explicit GOTO exit).
        fun pushValueAsCondition(operand: Atom) {
            emitAtom(mv, operand, null, false)
            // Re-box off the shape actually left on the stack, not the node type: a
            // Bool-returning `($cond $x)` is unboxed to a primitive by emitLambdaCall
            // even when its node resolved to Any — isTruthy(Object) needs the reference.
            stackShapeType(operand)?.takeIf { it.isGroundedValue() }
                ?.let { emitBoxingIfNeeded(it) }
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.JETTA_PROGRAM,
                "isTruthy",
                "(Ljava/lang/Object;)Z",
                false
            )
        }

        // Push an operand for a STRUCTURAL (`Object.equals`) comparison, which needs a reference.
        // A grounded literal leaves a primitive on the stack — `(== 4 (+ ln 2))`, where the right
        // operand is unreduced so the comparison is structural — so box it into its Grounded atom
        // (an int on the stack would fail the verifier at `equals`).
        fun pushComparisonOperandAsAtom(operand: Atom) {
            emitAtom(mv, operand, null, false)
            stackShapeType(operand)?.takeIf { it.isGroundedValue() }
                ?.let { wrapValueOnStackInGrounded(it) }
        }

        fun emitIntComparison(left: Atom, right: Atom, inverseOp: Int, elemType: GroundedType = GroundedType.INT) {
            pushComparisonOperand(left, elemType)
            pushComparisonOperand(right, elemType)
            val jumpIfFalse = Label()
            mv.visitJumpInsn(inverseOp, jumpIfFalse)
            mv.visitInsn(Opcodes.ICONST_1)
            mv.visitJumpInsn(Opcodes.GOTO, exit)
            mv.visitLabel(jumpIfFalse)
            mv.visitInsn(Opcodes.ICONST_0)
            mv.visitJumpInsn(Opcodes.GOTO, exit)
        }

        fun emitDoubleGt(left: Atom, right: Atom, branchOpcode: Int) {
            val labelTrue = Label()

            // Push operands: left, then right
            emitAtom(mv, left, null, false)
            coerceComparisonOperand(mv, stackShapeType(left), GroundedType.DOUBLE)
            emitAtom(mv, right, null, false)
            coerceComparisonOperand(mv, stackShapeType(right), GroundedType.DOUBLE)

            // Compare the two doubles (result is int)
            mv.visitInsn(Opcodes.DCMPG)

            // Branch to true if comparison passes
            mv.visitJumpInsn(branchOpcode, labelTrue)

            // False case: push 0
            mv.visitInsn(Opcodes.ICONST_0)
            mv.visitJumpInsn(Opcodes.GOTO, exit)

            // True case: push 1
            mv.visitLabel(labelTrue)
            mv.visitInsn(Opcodes.ICONST_1)
            // Falls through to exit
        }


        when (expr) {
            is Expression -> {
                val (op, left) = expr.atoms
                val right = expr.atoms.getOrNull(2)
                when ((op as? Special)?.value) {
                    Predefined.NOT -> {
                        mv.visitInsn(Opcodes.ICONST_1)
                        val label = Label()
                        emitBooleanExpr(mv, left, label)
                        mv.visitLabel(label)
                        mv.visitInsn(Opcodes.ISUB)
                    }

                    Predefined.AND -> {
                        val label = Label()
                        emitBooleanExpr(mv, left, label) // true or false on stack
                        mv.visitLabel(label)
                        mv.visitInsn(Opcodes.ICONST_0)
                        val next = Label()
                        mv.visitJumpInsn(Opcodes.IF_ICMPNE, next) // if true then check the right part
                        mv.visitInsn(Opcodes.ICONST_0)
                        mv.visitJumpInsn(Opcodes.GOTO, exit)
                        mv.visitLabel(next)
                        emitBooleanExpr(mv, right!!, exit)
                    }

                    Predefined.OR -> {
                        val label = Label()
                        emitBooleanExpr(mv, left, label)
                        mv.visitLabel(label)
                        mv.visitInsn(Opcodes.ICONST_0)
                        val next = Label()
                        mv.visitJumpInsn(Opcodes.IF_ICMPEQ, next)
                        mv.visitInsn(Opcodes.ICONST_1)
                        mv.visitJumpInsn(Opcodes.GOTO, exit)
                        mv.visitLabel(next)
                        emitBooleanExpr(mv, right!!, exit)
                    }

                    Predefined.XOR -> {
                        val label1 = Label()
                        emitBooleanExpr(mv, left, label1)
                        mv.visitLabel(label1)
                        val label2 = Label()
                        emitBooleanExpr(mv, right!!, label2)
                        mv.visitLabel(label2)
                        mv.visitInsn(Opcodes.IADD)
                        mv.visitInsn(Opcodes.ICONST_2)
                        mv.visitInsn(Opcodes.IREM) // not the best way but simple
                    }

                    Predefined.COND_EQ -> {
                        val cmp = numericCompareType(left, right!!)
                        if (cmp == GroundedType.DOUBLE) {
                            emitDoubleGt(left, right, Opcodes.IFEQ)
                        } else if (cmp == GroundedType.INT || cmp == GroundedType.BOOLEAN) {
                            emitIntComparison(left, right, Opcodes.IF_ICMPNE, cmp)
                        } else {
                            // Reference types (Atom, Symbol, etc.)
                            // If the right side is an Expression containing Variables,
                            // use Matcher.match for structural pattern matching
                            // (e.g., (== $var0 (And $a $b)) should match (And X Y))
                            //
                            // A `(quote X)` right operand is excluded: it is not a pattern but a
                            // request for X as DATA, which the left side's `emitAtom` grants by
                            // peeling the quote. Treating it as a pattern made the two sides mean
                            // different things — `(== (quote $a) (quote $b))`, which is how the
                            // reference `noreduce-eq` is written, compared `$a`'s VALUE against the
                            // literal term `(quote <value of $b>)` and was therefore False for every
                            // input. `for-each-in-atom` tests termination with it, so it recursed
                            // until the reduction pattern blew the stack.
                            if (right is Expression && containsVariable(right) && !isQuoteForm(right)) {
                                // Use Matcher.match(left, pattern) -> boolean
                                emitAtom(mv, left, null, false)
                                // a PATTERN, not an application: it is not type-checked
                                emitQuote(mv, right, typeCheck = false)
                                mv.visitMethodInsn(
                                    Opcodes.INVOKESTATIC,
                                    RuntimeNames.MATCHER,
                                    "structuralMatch",
                                    "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Z",
                                    false
                                )
                            } else {
                                pushComparisonOperandAsAtom(left)
                                pushComparisonOperandAsAtom(right!!)
                                mv.visitMethodInsn(
                                    Opcodes.INVOKEVIRTUAL,
                                    "java/lang/Object",
                                    "equals",
                                    "(Ljava/lang/Object;)Z",
                                    false
                                )
                            }
                            // equals()/structuralMatch() returns boolean (0 or 1)
                        }
                    }

                    Predefined.COND_NEQ -> {
                        val cmp = numericCompareType(left, right!!)
                        if (cmp == GroundedType.DOUBLE) {
                            emitDoubleGt(left, right, Opcodes.IFNE)
                        } else if (cmp == GroundedType.INT || cmp == GroundedType.BOOLEAN) {
                            emitIntComparison(left, right, Opcodes.IF_ICMPEQ, cmp)
                        } else {
                            // Reference types — use !Object.equals()
                            pushComparisonOperandAsAtom(left)
                            pushComparisonOperandAsAtom(right!!)
                            mv.visitMethodInsn(
                                Opcodes.INVOKEVIRTUAL,
                                "java/lang/Object",
                                "equals",
                                "(Ljava/lang/Object;)Z",
                                false
                            )
                            // Invert: 1 - equals_result
                            mv.visitInsn(Opcodes.ICONST_1)
                            mv.visitInsn(Opcodes.SWAP)
                            mv.visitInsn(Opcodes.ISUB)
                        }
                    }

                    Predefined.COND_GT -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleGt(left, right, Opcodes.IFGT)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPLE)
                        }
                    }

                    Predefined.COND_LT -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleGt(left, right, Opcodes.IFLT)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPGE)
                        }
                    }

                    Predefined.COND_GE -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleGt(left, right, Opcodes.IFGE)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPLT)
                        }
                    }

                    Predefined.COND_LE -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleGt(left, right, Opcodes.IFLE)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPGT)
                        }
                    }

                    // A non-comparison expression used as a condition — a predicate call
                    // `(is-var $x)`, a nested `(if …)`, any boolean-returning form. Evaluate
                    // it to a value and test truthiness at runtime (hyperon booleans are the
                    // symbols True/False; a grounded Boolean also counts). Leaves the int 0/1
                    // the caller's branch test expects.
                    else -> pushValueAsCondition(expr)
                }
            }

            // A bare boolean literal used directly as a condition — `(if True …)` — must
            // leave the int 0/1 the caller's IF_ICMPNE expects, not the Symbol/Grounded
            // object that emitAtom would push (which the verifier rejects against int).
            // Ordinary conditions are comparison Expressions handled above; this covers the
            // constant-condition and boolean-valued-Grounded cases.
            is Symbol -> when (expr.name) {
                "True" -> mv.visitInsn(Opcodes.ICONST_1)
                "False" -> mv.visitInsn(Opcodes.ICONST_0)
                // Any other symbol used as a condition is a value — test its truthiness.
                else -> pushValueAsCondition(expr)
            }

            is Grounded<*> -> if (expr.value is Boolean) {
                emitLoadBoolean(expr.value as Boolean)
            } else {
                pushValueAsCondition(expr)
            }

            // A bare value operand (most often a Variable that is a boxed Atom at runtime —
            // e.g. an `(and $a $b)` conjunct holding the symbol True) reduced to a primitive.
            else -> pushValueAsCondition(expr)
        }
    }

    private fun emitIf(mv: LocalVariablesSorter, arguments: List<Atom>, exit: Label?, doReturn: Boolean) {
        val (cond, thenExpr, elseExpr) = arguments
        val label = Label()
        emitBooleanExpr(mv, cond, label)
        mv.visitLabel(label)
        mv.visitInsn(Opcodes.ICONST_1)
        val elseLabel = Label()
        mv.visitJumpInsn(Opcodes.IF_ICMPNE, elseLabel)
        // Value-producing if (the body of a Match branch / an argument): neither branch
        // returns nor jumps to an outer exit, so the then-branch must jump PAST the else
        // to a join — otherwise it falls through and both branches' values pile on the
        // stack (ASM Frame.merge fails). For the doReturn / exit cases each branch already
        // leaves via areturn / GOTO exit, so no join is needed.
        val joinLabel = if (!doReturn && exit == null) Label() else null
        // When the two arms leave DIFFERENT JVM stack types — a grounded primitive vs an
        // object Atom, as in a 2-arg `(if cond then)` whose synthesized `()` else is an
        // Expression — the join (or the method return) merges `int` with a reference and the
        // verifier rejects it. Homogenize to Atom: wrap the primitive arm in Grounded (which
        // IS an Atom). Only in the value-producing path, where each arm leaves its value on
        // the stack right before the join so we can wrap in place.
        val thenPrim = (thenExpr.type as? GroundedType)?.takeIf { it.isGroundedValue() }
        val elsePrim = (elseExpr.type as? GroundedType)?.takeIf { it.isGroundedValue() }
        val homogenize = joinLabel != null && (thenPrim == null) != (elsePrim == null)
        emitAtom(mv, thenExpr, exit, doReturn)
        if (homogenize && thenPrim != null) wrapValueOnStackInGrounded(thenPrim)
        if (joinLabel != null) mv.visitJumpInsn(Opcodes.GOTO, joinLabel)
        mv.visitLabel(elseLabel)
        emitAtom(mv, elseExpr, exit, doReturn)
        if (homogenize && elsePrim != null) wrapValueOnStackInGrounded(elsePrim)
        if (joinLabel != null) mv.visitLabel(joinLabel)
    }

    // FIXME: controversial, consider other options e.g. Atom <- Typed
    private fun Atom.type(): Atom =
        when (this) {
            is GroundedType -> this.type!!
            is Variable -> this.type!!
            is Expression -> this.type!!
            is Grounded<*> -> this.type!!
            else -> TODO("$this")
        }

    private fun castIfNeeded(mv: MethodVisitor, type: Atom, requiredType: Atom) {
        if (type == requiredType) return
        if (type == GroundedType.INT && requiredType == GroundedType.DOUBLE) {
            mv.visitInsn(Opcodes.I2D)
            return
        }
        // Arithmetic over a value that is an Atom at runtime (an untyped function result
        // or a free/Atom-typed variable that is a Grounded number) — `(+ (foo) (bar))`.
        // Matches hyperon's grounded-op semantics: reduce the operand to its number.
        // Unwrap the Grounded and unbox to the required primitive (Number.doubleValue
        // copes when the Grounded holds an Int but a Double is required).
        if ((type == GroundedType.ATOM || type == GroundedType.ANY) &&
            requiredType is GroundedType && requiredType.isGroundedValue()
        ) {
            // An `Any` (Object) slot may hold the bare box a call site produced from a computed
            // primitive as well as a `Grounded` — `(: r (-> Any Any))` over `(r (+ 1 2))` passed
            // an `Integer` and the direct `Grounded` cast threw. `Atom` slots hold Atoms by
            // construction and keep the direct unwrap, so the hot path is unchanged.
            if (type == GroundedType.ANY) unwrapReferenceToPrimitive(mv, requiredType)
            else unwrapGroundedToPrimitive(mv, requiredType)
            return
        }
        TODO("castIfNeeded $type -> $requiredType")
    }

    private fun emitDivide(
        mv: LocalVariablesSorter,
        arguments: List<Atom>,
        doReturn: Boolean
    ) {
        emitAtom(mv, arguments[0], null, false)
        castIfNeeded(mv, arguments[0].type(), GroundedType.DOUBLE)
        emitAtom(mv, arguments[1], null, false)
        castIfNeeded(mv, arguments[1].type(), GroundedType.DOUBLE)
        mv.visitInsn(Opcodes.DDIV)
        if (doReturn) {
            boxPrimitiveForReferenceReturn(GroundedType.DOUBLE)
            emitReturn(mv)
        }
    }

    private fun emitDiv(
        mv: LocalVariablesSorter,
        arguments: List<Atom>,
        doReturn: Boolean
    ) {
        emitAtom(mv, arguments[0], null, false)
        castIfNeeded(mv, arguments[0].type(), GroundedType.INT)
        emitAtom(mv, arguments[1], null, false)
        castIfNeeded(mv, arguments[1].type(), GroundedType.INT)
        mv.visitInsn(Opcodes.IDIV)
        if (doReturn) {
            boxPrimitiveForReferenceReturn(GroundedType.INT)
            emitReturn(mv)
        }
    }

    private fun emitMod(
        mv: LocalVariablesSorter,
        arguments: List<Atom>,
        doReturn: Boolean
    ) {
        emitAtom(mv, arguments[0], null, false)
        castIfNeeded(mv, arguments[0].type(), GroundedType.INT)
        emitAtom(mv, arguments[1], null, false)
        castIfNeeded(mv, arguments[1].type(), GroundedType.INT)
        mv.visitInsn(Opcodes.IREM)
        if (doReturn) {
            boxPrimitiveForReferenceReturn(GroundedType.INT)
            emitReturn(mv)
        }
    }

    /**
     * D2.2 (tier i): if [atom] is a grounded arithmetic application with a concrete non-numeric
     * operand (today `String`), the `(Error <atom> (BadArgType <pos> Number <actual>))` atom to
     * emit in its place, else null. `pos` is 1-based over the operands. Mirrors the resolver's
     * [net.singularity.jetta.compiler.frontend.resolve.Context] `hasGroundedArithmeticTypeError`
     * detection, and is only consulted once the resolver has stamped the node `ATOM`.
     */
    private fun groundedArithmeticError(atom: Expression): Expression? {
        atom.atoms.drop(1).forEachIndexed { i, operand ->
            if (operand.type == GroundedType.STRING) {
                val badArg = Expression(Symbol("BadArgType"), Grounded(i + 1), Symbol("Number"), Symbol("String"))
                return Expression(Symbol("Error"), atom, badArg)
            }
        }
        return null
    }

    /** The MeTTa-level type name of a grounded value type (the name hyperon uses in a
     *  `BadArgType`): the numeric tower collapses to `Number`, the rest map by name. */
    private fun mettaTypeName(t: Atom?): String = when (t) {
        GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE -> "Number"
        GroundedType.STRING -> "String"
        GroundedType.BOOLEAN -> "Bool"
        else -> "%Undefined%"
    }

    /**
     * D2.4 (increment 1): build the `(Error <call> (BadArgType <pos> <exp> <act>))` atom for a
     * type-errored `==`/`!=`. `==` is grounded `(-> $t $t Bool)`, so `$t` binds to the first
     * operand's type and any later operand of a different type is the offender. Report its
     * 1-based position, the expected type (arg0's), and its actual type — mirroring hyperon's
     * left-to-right binding (`(== 5 "S")` → `(BadArgType 2 Number String)`; the reversed
     * `(== "S" 5)` → `(BadArgType 2 String Number)`). Returns null if no mismatch is found.
     */
    private fun comparisonBadArgType(atom: Expression): Expression? {
        val operands = atom.atoms.drop(1)
        if (operands.size < 2) return null
        val expected = mettaTypeName(operands[0].type)
        operands.drop(1).forEachIndexed { i, operand ->
            val actual = mettaTypeName(operand.type)
            if (actual != expected) {
                val badArg = Expression(Symbol("BadArgType"), Grounded(i + 2), Symbol(expected), Symbol(actual))
                return Expression(Symbol("Error"), atom, badArg)
            }
        }
        return null
    }

    /**
     * D2.4 (increment 4): the first argument of an inert/undefined application that is itself a
     * statically-known grounded type error, as its `(Error … (BadArgType …))` atom — or null if no
     * argument statically errors. Errors are absorbing in hyperon: reducing `(f (+ 5 "S"))` reduces
     * the argument first, surfaces its error, and that error becomes the whole application's value.
     * Only the compile-time-decidable grounded cases (a String operand of `+`/`-`/`*`, a
     * numeric-vs-String `==`/`!=`) are recognised here — the same shapes [emitArithmetics] /
     * the COND_EQ branch turn into errors in a value position. Not recursive (a direct argument
     * only), matching the `(f (+ 5 "S"))` shape.
     */
    private fun firstStaticArgError(atom: Expression): Expression? {
        atom.atoms.drop(1).forEach { arg ->
            if (arg is Expression && arg.type == GroundedType.ATOM) {
                when ((arg.atoms.firstOrNull() as? Special)?.value) {
                    Predefined.PLUS, Predefined.MINUS, Predefined.TIMES ->
                        groundedArithmeticError(arg)?.let { return it }
                    Predefined.COND_EQ, Predefined.COND_NEQ ->
                        comparisonBadArgType(arg)?.let { return it }
                }
            }
        }
        return null
    }

    /**
     * D2.4 (increment 2): whether a STRUCTURAL `==`/`!=` (reference operands) warrants a runtime
     * type check. The custom types being compared live as `:` facts, so the error can only be
     * decided at runtime ([net.singularity.jetta.runtime.JettaProgram.typeCheckError]). Gated
     * tightly: the program must declare types at all ([declaredTypeNames]), both operands must be
     * stable source terms (non-`Variable`), and the comparison must be structural
     * ([numericCompareType] `== null`) — a numeric/Bool comparison cannot carry a custom-type
     * mismatch, and hot untyped code (no `:` facts) pays nothing.
     */
    private fun needsRuntimeComparisonTypeCheck(operands: List<Atom>): Boolean =
        declaredTypeNames.isNotEmpty() &&
            operands.size == 2 &&
            operands.none { it is Variable } &&
            numericCompareType(operands[0], operands[1]) == null

    /**
     * Emit a value-position structural `==`/`!=` guarded by an eval-time type check (D2.4
     * increment 2). Reconstruct `(== a b)`, ask `JettaProgram.typeCheckError`: a non-null result is
     * the `(Error … (BadArgType …))` atom (the comparison's value); a null means well-typed /
     * gradual, so fall through to the ordinary Bool comparison. Both outcomes leave a single Atom
     * (an `Error` expression or a `Grounded<Bool>`) on the stack, so they merge cleanly. Only called
     * with `doReturn == false`; honours [exit] (jump) or leaves the value on the stack (join).
     */
    private fun emitComparisonWithTypeCheck(mv: LocalVariablesSorter, atom: Expression, exit: Label?) {
        emitQuote(mv, atom)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_PROGRAM,
            "typeCheckError",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
            false,
        )
        val wellTyped = Label()
        val join = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, wellTyped)
        // Non-null: the Error atom on the stack IS the result — jump past the Bool path.
        mv.visitJumpInsn(Opcodes.GOTO, join)
        mv.visitLabel(wellTyped)
        mv.visitInsn(Opcodes.POP) // drop the null
        // Well-typed: the ordinary Bool comparison. emitIf(exit=null) leaves the raw primitive
        // boolean on the stack; box it into a Grounded<Bool> so BOTH edges reaching [join] carry an
        // Atom (an `Error` expression or a `Grounded`) — merging a primitive with a reference is a
        // VerifyError (`top` stack slot). The epilogue's boxing is bypassed (this branch `return`s
        // from emitAtom), so the boxing is done here explicitly.
        emitIf(mv, listOf(atom, Grounded(true), Grounded(false)), null, false)
        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
        mv.visitLabel(join)
        if (exit != null) mv.visitJumpInsn(Opcodes.GOTO, exit)
    }

    /**
     * An unreducible arithmetic form whose operand is a symbol: emit `(Error … (BadArgType …))` when
     * that symbol has a declared non-numeric type, else the inert form itself. The decision must be
     * made at runtime because `:` declarations are space facts read through
     * [net.singularity.jetta.runtime.JettaProgram.typeCheckError], which honours the run's watermark
     * — so the same `(+ ln 2)` is unreduced above `(: ln LN)` and an error below it. Both edges leave
     * an Atom on the stack, so no boxing is needed at the join.
     */
    /**
     * hyperon's errors are ABSORBING: when an argument reduces to `(Error …)`, the enclosing
     * application IS that error, not a comparison result. D2.4 increment 4 does this for
     * statically-known argument errors (`firstStaticArgError`); here the verdict is only knowable at
     * run time, since it depends on a `:` declaration in the space — c1 asserts the same
     * `(== 4 (+ ln 2))` as `False` above `(: ln LN)` and as the inner error below it.
     *
     * Each errorable operand is asked about in turn ([net.singularity.jetta.runtime.JettaProgram.typeCheckError]);
     * the first non-null answer IS the result of the comparison. Only reached in a value position,
     * where an `(Error …)` atom and a `Grounded<Bool>` are interchangeable to the consumer — hence
     * boxing the Bool edge so both edges into the join carry an Atom.
     */
    private fun emitComparisonWithArgErrorCheck(
        mv: LocalVariablesSorter,
        atom: Expression,
        operands: List<Expression>,
        exit: Label?
    ) {
        val join = Label()
        operands.forEach { operand ->
            emitQuote(mv, operand)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.JETTA_PROGRAM,
                "typeCheckError",
                "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                false,
            )
            val wellTyped = Label()
            mv.visitInsn(Opcodes.DUP)
            mv.visitJumpInsn(Opcodes.IFNULL, wellTyped)
            mv.visitJumpInsn(Opcodes.GOTO, join) // the Error atom on the stack IS the result
            mv.visitLabel(wellTyped)
            mv.visitInsn(Opcodes.POP) // drop the null and try the next operand
        }
        emitIf(mv, listOf(atom, Grounded(true), Grounded(false)), null, false)
        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
        mv.visitLabel(join)
        if (exit != null) mv.visitJumpInsn(Opcodes.GOTO, exit)
    }

    /** Is [atom] an application of the `change-state!` builtin (the one type-checked write)? */
    private fun isStateWrite(atom: Expression): Boolean =
        atom.resolved?.jvmMethod?.name == CHANGE_STATE

    /**
     * `(change-state! <state> <value>)` guarded by an eval-time type check of the SURFACE form:
     * a state is typed by what it was created with, so writing a value of another type is
     * `(Error <the application as written> (BadArgType 2 …))` and the write does not happen.
     * The quoted expression is what lets the error echo the original argument expressions rather
     * than the state they reduce to. Well-typed (or gradually typed) writes fall through to the
     * ordinary call, so nothing else changes.
     */
    private fun emitStateWriteWithTypeCheck(
        mv: LocalVariablesSorter,
        atom: Expression,
        name: String,
        arguments: List<Atom>,
    ) {
        emitQuote(mv, atom)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_PROGRAM,
            "typeCheckError",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
            false,
        )
        val wellTyped = Label()
        val join = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, wellTyped)
        mv.visitJumpInsn(Opcodes.GOTO, join) // the Error atom on the stack IS the result
        mv.visitLabel(wellTyped)
        mv.visitInsn(Opcodes.POP) // drop the null
        emitCall(mv, name, arguments, atom.resolved)
        mv.visitLabel(join)
    }

    private fun emitInertArithmeticWithTypeCheck(mv: LocalVariablesSorter, atom: Expression) {
        emitQuote(mv, atom)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_PROGRAM,
            "typeCheckError",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
            false,
        )
        val unreduced = Label()
        val join = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, unreduced)
        mv.visitJumpInsn(Opcodes.GOTO, join)
        mv.visitLabel(unreduced)
        mv.visitInsn(Opcodes.POP) // drop the null
        emitQuote(mv, atom)
        mv.visitLabel(join)
    }

    private fun emitArithmetics(
        mv: LocalVariablesSorter,
        op: Atom,
        arguments: List<Atom>,
        type: GroundedType,
        doReturn: Boolean
    ) {
        fun operation() {
            when ((op as? Special)?.value) {
                Predefined.PLUS -> when (type) {
                    GroundedType.INT -> mv.visitInsn(Opcodes.IADD)
                    GroundedType.DOUBLE -> mv.visitInsn(Opcodes.DADD)
                    else -> TODO()
                }

                // `*` and `-` must honour the operand type just like `+`: when the inferred
                // result type is DOUBLE (e.g. `(* 3 5.5)`, `(- 8 …)` with a float operand) the
                // operands were promoted to double by castIfNeeded, so an integer IMUL/ISUB
                // would read a double off the stack → VerifyError. Dispatch on `type`.
                Predefined.TIMES -> when (type) {
                    GroundedType.INT -> mv.visitInsn(Opcodes.IMUL)
                    GroundedType.DOUBLE -> mv.visitInsn(Opcodes.DMUL)
                    else -> TODO()
                }

                Predefined.MINUS -> when (type) {
                    GroundedType.INT -> mv.visitInsn(Opcodes.ISUB)
                    GroundedType.DOUBLE -> mv.visitInsn(Opcodes.DSUB)
                    else -> TODO()
                }

                else -> TODO("Not implemented $op")
            }
        }
        emitAtom(mv, arguments[0], null, false)
        castIfNeeded(mv, arguments[0].type(), type)
        emitAtom(mv, arguments[1], null, false)
        castIfNeeded(mv, arguments[1].type(), type)
        operation()
        maxStack += 2
        for (i in 2..<arguments.size) {
            emitAtom(mv, arguments[i], null, false)
            castIfNeeded(mv, arguments[i].type(), type)
            operation()
            maxStack++
        }
        if (doReturn) {
            boxPrimitiveForReferenceReturn(type)
            emitReturn(mv)
        }
    }

    /**
     * A grounded-arithmetic body in RETURN position leaves a raw primitive on the stack; when
     * the enclosing function/lambda is declared to return a REFERENCE (Atom/Any), that primitive
     * must be boxed into a `Grounded` — otherwise ARETURN sees an int (VerifyError). The
     * arithmetic paths return early rather than falling through [emitAtom]'s tail, so they
     * never reach [coerceForReturn]; mirror its BOX branch here. First needed by the lift
     * `(\ ($v:Atom) (+ $v 1))` that a barrier argument like `(+ (superpose (1 2 3)) 1)` produces.
     */
    private fun boxPrimitiveForReferenceReturn(type: GroundedType) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        if (rt is GroundedType && rt.isGroundedValue()) return
        if (!type.isGroundedValue()) return
        wrapValueOnStackInGrounded(type)
    }

    companion object {
        /** Grounded arithmetic heads — the ops whose result is a number, so a non-numeric operand
         *  makes the whole form unreducible rather than a computation. */
        private val ARITHMETIC_OPS = setOf(
            Predefined.PLUS, Predefined.MINUS, Predefined.TIMES,
            Predefined.DIVIDE, Predefined.DIV, Predefined.MOD,
        )

        /** The `change-state!` builtin's runtime method name — the one type-checked state write. */
        private const val CHANGE_STATE = "change-state!"
    }
}

private fun emitPop(mv: LocalVariablesSorter) {
    mv.visitMethodInsn(
        Opcodes.INVOKESTATIC,
        RuntimeNames.MATCHER,
        "pop",
        "()V",
        false
    )
}