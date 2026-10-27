package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Handle
import org.objectweb.asm.Label
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

class FunctionEmitter(
    private val mv: LocalVariablesSorter,
    private val function: FunctionLike,
    /**
     * Name of the module being compiled (the string `__main` passes to `JettaProgram.init`).
     * Baked in at every `&self` reference so the runtime registry resolves the owner space
     * without a thread-local "current" space.
     */
    private val moduleSpaceName: String,
    /** Internal name of the class owning this method and its lambda body methods (indy sites). */
    private val enclosingClassInternalName: String,
    /**
     * Top-level functions with an explicit `(: f (-> …))` declaration in this module's space.
     * Only these get the eval-time type-check prologue ([maybeEmitTypeCheckPrologue]), so
     * untyped hot code pays no per-call check.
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

    // Set only while emitting a scalar-Match branch body (and its nested if-arms): the
    // `doReturn` path then coerces the value to the function's return type. Other return
    // sites already leave a correctly-typed value; coercing there would double-unwrap.
    private var scalarReturnCoercion = false

    // Whether the body touches the thread-local binding stack (`Matcher`). If not, the
    // per-call push/pop frame is a no-op and is elided. See [computeUsesMatcher].
    private val usesMatcher: Boolean = computeUsesMatcher()

    /**
     * The source term of a top-level `!`-run, or `null` for every other function: only
     * `__main_<k>` — one generated per `!`-form, see `Context.normalizeMainForCodegen` — is a run,
     * and its body IS the run's term.
     */
    private fun topLevelRunTerm(): String? {
        val name = (function as? FunctionDefinition)?.name ?: return null
        // "__main_" = FunctionRewriter.MAIN + "_", spelled out as in the RUN_SEQ branch.
        if (!name.startsWith("__main_")) return null
        if (name.removePrefix("__main_").toIntOrNull() == null) return null
        return renderRunTerm(function.body)
    }

    /**
     * The term as a program would write it. Not `Atom.toString()`, which appends inferred
     * types to an [Expression] (`(println! (down 5):Int):Atom`).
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
            mv.visitMaxs(0, 0)
            return
        }

        // A top-level run that exhausts the stack answers `(Error <run> StackOverflow)` when the
        // program set `max-stack-depth`; otherwise `Errors.stackOverflow` returns the original
        // error. Registered BEFORE the body's catch-all `Matcher` finally (ASM writes the table in
        // call order) so this handler wins. When it runs the stack is unwound to this frame, so
        // allocating the term is safe.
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
        mv.visitMaxs(0, 0)
    }

    private fun emitBody() {
        if (!usesMatcher) {
            // No binding-stack frame: no push/pop, no finally. emitReturn skips its pop too.
            maybeEmitTypeCheckPrologue(mv)
            emitAtom(mv, function.body, null, true)
            return
        }

        val matcherType = RuntimeNames.MATCHER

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
                    // hyperon registers `True`/`False` as grounded-Bool tokens, the same value
                    // every comparison yields, so a value-position literal is `Grounded<Boolean>`.
                    // Condition and Bool-return positions intercept the symbol earlier and use
                    // the primitive. A user's own truth token like `T` stays a Symbol.
                    atom.name == "True" || atom.name == "False" -> {
                        emitLoadBoolean(atom.name == "True")
                        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
                    }
                    // &self materialises as the owner module's space name, looked up by the
                    // runtime via SpaceRegistry.
                    atom.name == Predefined.SELF -> mv.visitLdcInsn(moduleSpaceName)
                    // Any other &-name refers to a space registered under that name; an
                    // unknown name resolves to an empty space.
                    atom.name.startsWith("&") -> mv.visitLdcInsn(atom.name)
                    else -> {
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

            // A bare operator in a data position, e.g. `+` in `(get-type +)`: materialize the
            // `Special` object, as `emitQuote` does.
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
                // An arrow type used as a value becomes the `(-> …)` Expression, built by
                // the quote machinery.
                emitQuote(mv, Expression(listOf(Special(Predefined.ARROW)) + atom.types))
            }

            else -> TODO("Not implemented yet $atom")
        }
    }

    private fun emitLineNumber(atom: Atom) {
        atom.position?.let {
            val label = Label()
            mv.visitLabel(label)
            mv.visitLineNumber(it.start.line, label)
        }
    }

    private fun emitAtom(
        mv: LocalVariablesSorter,
        atom: Atom,
        exit: Label?,
        doReturn: Boolean,
        needBoxing: Boolean = false
    ) {
        emitLineNumber(atom)
        // `True`/`False` returned from a scalar `Bool` function is the primitive the descriptor's
        // `Z` expects, not the boxed value emitLoad would push. Multivalued Bool functions
        // return a `List` and take the ARETURN path.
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
                // `()` is a value with no head to dispatch on (e.g. the synthesized else arm
                // of `(if cond then)`).
                if (atom.atoms.isEmpty()) {
                    emitQuote(mv, atom)
                    if (doReturn) mv.visitInsn(Opcodes.ARETURN)
                    return
                }
                // A grounded operator short of its operands is a partial application, i.e.
                // data; quote it so variable-head dispatch can complete it at runtime.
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
                            // Arithmetic typed ATOM is data (e.g. `(superpose (+ - *))`); real
                            // arithmetic is always typed INT/DOUBLE.
                            if (atom.type == GroundedType.ATOM) {
                                // A concrete non-numeric operand makes it an eval-time
                                // `(Error <expr> (BadArgType pos Number <actual>))`.
                                val err = groundedArithmeticError(atom)
                                when {
                                    err != null -> emitQuote(mv, err)
                                    // A symbol operand may have a declared type, and `:` facts live
                                    // in the space: `(+ ln 2)` is unreduced before `(: ln LN)` and
                                    // BadArgType after it, so decide at runtime.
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
                            // In __main each argument is an independent `!` run: clear bindings
                            // between them. RUN_SEQ also desugars `let` in ordinary functions,
                            // where bindings must persist. ("__main" = FunctionRewriter.MAIN.)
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
                            // A binary `(= a b)` in a value position (top-level rules were
                            // partitioned out by FunctionRewriter) is dispatched so a reflective
                            // rule like `(= (= $x $x) T)` can rewrite it; with no such rule it
                            // reduces to itself.
                            if (arguments.size == 2) {
                                emitExpressionHeadDispatchCall(mv, atom)
                            } else {
                                emitQuote(mv, atom)
                            }
                        }
                        Predefined.ANNOTATION,
                        Predefined.TYPE,
                        Predefined.ARROW -> {
                            // `(@ doc …)` / `(: … …)` / `(-> …)` are inert data.
                            emitQuote(mv, atom)
                        }
                        Predefined.COND_EQ, Predefined.COND_NEQ -> when {
                            // The resolver types `==`/`!=` ATOM on a concrete numeric-vs-String
                            // mismatch: the value is `(Error <expr> (BadArgType …))`, not a Bool.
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

                            // Comparing custom-typed operands may be a BadArgType when their
                            // declared types don't unify; `:` facts live in the space, so check at
                            // runtime. Only in a value position, where an `(Error …)` and a
                            // `Grounded<Bool>` are interchangeable; the tail keeps the primitive.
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
                            // An order comparison typed ATOM has an uncomputable operand, e.g.
                            // `(> 4 (+ ln 2))`; hyperon leaves it unreduced, so emit it as data.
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
                            // A state write is type-checked against the surface application, before
                            // its arguments reduce, so the error echoes `(change-state! (new-state 1)
                            // "S")` as hyperon does; `change-state!` checks the reduced values too.
                            if (isStateWrite(atom)) {
                                emitStateWriteWithTypeCheck(mv, atom, func.name, arguments)
                            } else {
                                emitCall(mv, func.name, arguments, atom.resolved)
                            }
                        } else {
                            // Errors are absorbing: an inert application with a statically-known
                            // argument error (`(f (+ 5 "S"))`) reduces to its first such error.
                            val argErr = firstStaticArgError(atom)
                            if (argErr != null) {
                                emitQuote(mv, argErr)
                            } else {
                                // A data constructor like `(Cons …)`: quote it, but a constructor
                                // does not suppress reduction of its arguments, so nested calls
                                // are evaluated.
                                emitQuote(mv, atom, evalCalls = true)
                            }
                        }
                    }

                    is Variable -> {
                        if (func.type is ArrowType) {
                            emitLambdaCall(mv, func, arguments)
                        } else {
                            // Variable head of unknown type: let JettaCallSite decide at runtime.
                            emitDispatchCall(mv, func, arguments)
                        }
                    }

                    is Lambda -> emitInlineLambdaCall(mv, func, arguments)

                    else -> {
                        // An Expression-headed form `((h …) a …)`, e.g. the curried
                        // `(((curry +) 2) 3)`, is dispatched through JettaCallSite so space rules
                        // can rewrite it; an inert tuple matches no rule and comes back unchanged.
                        // Any other head is quoted with its nested calls evaluated.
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
                    // A destructured variable is an Atom at runtime; unwrap it where it is
                    // used as a primitive.
                    val t = atom.type
                    if (t is GroundedType && t.isGroundedValue()) {
                        unwrapGroundedToPrimitive(mv, t)
                    }
                } else {
                    val paramIndex = function.getParameterIndex(atom)
                    if (paramIndex >= 0) {
                        emitLoadVar(mv, atom, function.params)
                    } else {
                        // A free variable in a value position: an earlier sub-expression may
                        // have bound it (`(if (== (get-state (status (Goal $goal))) active)
                        // $goal …)`), so resolve it against the live bindings. Unbound, it
                        // resolves to itself.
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
                    // A captured variable may be a destructured pattern binding held in a
                    // local slot of the enclosing match branch, not a parameter.
                    val destrSlot = destructuredLocals[it.name]
                    if (destrSlot != null) {
                        mv.visitVarInsn(Opcodes.ALOAD, destrSlot)
                    } else {
                        emitLoadVar(mv, it, function.params)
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
        // A multivalued call leaves a `List` on the stack whatever its element `type`; it
        // needs no boxing.
        val isMultivaluedCall = (atom as? Expression)?.resolved?.isMultiValued == true
        if (needBoxing && !isMultivaluedCall) {
            // A boxed Bool becomes Grounded<Boolean> (an Atom rendering True/False), not a raw
            // java.lang.Boolean. A `True`/`False` literal is already Grounded (type ATOM).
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
     * A grounded arithmetic form computable right here, e.g. `(+ 2 2)` in `(ln (+ 2 2))`, which
     * hyperon reduces to `(ln 4)`. It has no `resolved` symbol, so [emitQuote] asks this instead.
     * Arithmetic over an unreducible operand is typed `ATOM` and stays inert: `(> 4 (+ ln 2))`.
     */
    private fun isGroundedArithmetic(atom: Expression): Boolean {
        val head = atom.atoms.firstOrNull() as? Special ?: return false
        val type = atom.type
        if (head.value !in ARITHMETIC_OPS || type !is GroundedType || !type.isGroundedValue()) {
            return false
        }
        // Only literal operands (or nested arithmetic over them). A variable or call operand is
        // excluded: in a match template like `(stv (* $s (s-tv (TV $y))) …)` it is still unbound.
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
     * The check never descends into sub-terms, deliberately: expected data such as
     * `((Error (Cons S (Cons Z Nil)) (BadArgType …)))` contains the ill-typed term itself and
     * must not be rewritten into a doubly-wrapped error.
     *
     * [typeCheck] is off for a term built into a fully-inert parameter slot, which the callee
     * must read as written.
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
     * An inert application like `(Cons S (Cons Z Nil))` has no compiled function and hence no
     * [maybeEmitTypeCheckPrologue]; check it against the head's declared arrow here.
     * `JettaProgram.typeCheckInert` answers the `(Error …)` term or the term itself, an
     * `Expression` either way.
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
     * `(Error …)`-termination for one top-level `!`-run: hand a copy of the step's result to
     * [net.singularity.jetta.runtime.Errors.checkRunResult], which throws on an error term, as the
     * reference stops the script there (`MettaRunnerMode::TERMINATE`).
     *
     * `DUP` keeps the step's value on the stack (the last one is `__main`'s result). Emitted only
     * for a reference-typed step: a primitive or `Unit` cannot be an error term, and `DUP` of a
     * category-2 primitive would be wrong.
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
        // `(__force $x)` is never data: the rewriter put it where the VALUE of a held parameter is
        // needed.
        if (atom is Expression && isForcedHeldParam(atom)) {
            emitAtom(mv, atom, null, false)
            return
        }
        // The compiler's internal quote is never part of the program's term: nested in data it
        // stands for its content.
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
                    // Applicative order: with evalCalls, a reducible scalar call nested in the
                    // constructor is evaluated and its value stored. A multivalued call is left
                    // to CanonicalForm lifting; inert data and `quote`d content are quoted.
                    val subType = sub.type
                    // An applied lambda is a `let`, a value like any other call. One whose body
                    // is a bag stays quoted: lifting it is CanonicalForm's job.
                    val appliedLambdaResult = (sub as? Expression)?.atoms?.firstOrNull() as? Lambda
                    // `($f $x)` with `$f` of arrow type is a call too, e.g. under
                    // `(: fmap-i (-> (-> $a $b) …))`. [emitLambdaCall] handles a compiled lambda
                    // or an inert curried term at run time.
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
                            // The result's static type is the erased `Atom`, but it may be a boxed
                            // value; coerce it to an Atom before the `Atom[]` store.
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
                    // A primitive parameter captured into quoted data: load it by the param
                    // node's type (the in-quote occurrence is typed only Atom), box it and wrap
                    // it in a Grounded.
                    mv.visitTypeInsn(Opcodes.NEW, Type.getInternalName(Grounded::class.java))
                    mv.visitInsn(Opcodes.DUP)
                    emitLoadVar(mv, param, function.params)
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
                    // A parameter, or a fresh Variable for a free pattern variable.
                    emitLoadVar(mv, atom, function.params)
                    if (paramType == GroundedType.ANY) {
                        // An `Any` slot is an unnarrowed `Object` (e.g. a space reference travels
                        // as a bare String); coerce it to an Atom before the `Atom[]` store.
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
                // A lambda inside quoted data (e.g. under an unresolved head) is embedded as its
                // `JettaFunction`, wrapped in a Grounded since `Atom[]` cannot hold it; it stays
                // reachable for a later application.
                emitAtom(mv, atom, null, false)
                wrapValueOnStackInGrounded(GroundedType.ANY)
            }

            is ArrowType -> {
                // Reify the [ArrowType] the rewriter folded `(-> …)` into back to the surface
                // Expression, so it compares equal to what `get-type` produces at runtime.
                emitQuote(mv, Expression(listOf(Special(Predefined.ARROW)) + atom.types))
            }

            else -> TODO("Not implemented yet $atom")
        }
    }

    /**
     * Eval-time `BadArgType` prologue for a `(: f (-> …))`-declared function: before any clause
     * matches, rebuild `(f arg…)` from the parameters and ask
     * [net.singularity.jetta.runtime.JettaProgram.typeCheckError]; a non-null `(Error …)` is
     * returned at once (`(Add S Z)` errors instead of reducing), null falls through.
     *
     * Emitted only for declared functions with all-`Atom` params and a scalar `Atom` return (a
     * primitive or List return slot cannot hold an Error atom). Skipped when every parameter is
     * declared literally as the meta-type `Atom`: `TypeEngine.checkApp` skips such parameters, so
     * the check could never fire. `param.type == ATOM` is only the JVM representation, to which
     * every unknown type erases; [FunctionDefinition.declaredAtomParams] holds the surface spelling.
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
        // Non-null: the `(Error …)` atom is the call's result; emitReturn pops the frame.
        emitReturn(mv)
        mv.visitLabel(cont)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * Relational-dispatch prologue for a Match mixing a guarded clause (`(Mortal Socrates)`) with a
     * wildcard clause (`(Mortal $x)`): a free-variable argument would fail the guard and be
     * swallowed by the wildcard, losing the clause it unifies with. `reduceRelationalIfFree`
     * returns the relational bag when an argument is an unbound Variable, else null for normal
     * dispatch; a non-null bag is returned after popping the frame. Other shapes keep their paths.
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
        // A Match in a function not marked multivalued has at most one matching branch: it
        // compiles to a scalar if-else chain, with no List and no map?/flat-map? composition.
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

        // Non-reduction fallback: if no clause head unifies, `(f a…)` stays itself, which differs
        // from reducing to the empty result. So the trigger is a `matched` flag (set when any
        // branch's guards pass), not result.isEmpty(). Needed only for a named function with
        // some guarded branch, by a cond or by rule visibility (sourceOrdinal >= 0).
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
     * Scalar Match: an if-else chain over the branches, each returning its body via the
     * `doReturn` path (an `if` body fans out into per-arm returns, so no join is needed).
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
        val prev = scalarReturnCoercion
        scalarReturnCoercion = true
        emitAtom(mv, branch.body, null, doReturn = true)
        scalarReturnCoercion = prev
        restoreDestructuring(savedLocals)
        // elseLabel is a jump target when EITHER a cond guard OR a visibility guard was emitted.
        if (branch.cond != null || branch.sourceOrdinal >= 0) mv.visitLabel(elseLabel)
    }

    /**
     * No branch of a scalar Match matched: a reference return answers the inert
     * `(funcName args…)`; a primitive return cannot hold it, so throw.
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
     * Build an `Object[]` of the call's arguments: primitives boxed, Atom params through
     * `Matcher.resolveBinding` (caller free variables appear as their values), others raw.
     */
    private fun emitParamArgsArray(mv: LocalVariablesSorter) {
        emitLoadInt(function.params.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        function.params.forEachIndexed { i, param ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            val slot = i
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
     * Multivalued non-reduction fallback (see [emitMatch]): rebuild `(funcName args…)` and add
     * [net.singularity.jetta.runtime.functions.JettaCallSite.reduceOrInert]'s bag to the result.
     * That tries space `(= (funcName args…) $r)` unification first, which can bind free-variable
     * arguments the compiled path cannot, and answers the inert term only when no rule unifies.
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
        // Skip a clause whose `=` rule is declared below the running `!`-form (hyperon's
        // interleaved semantics). Only rules preceded by a run have ordinal >= 0. Checked before
        // the cond guard so a hidden rule never evaluates its pattern.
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
        // Resolve Atom params against the caller's bindings before testing the condition.
        for (i in function.params.indices) {
            if (function.params[i].type != GroundedType.ATOM) continue
                mv.visitVarInsn(Opcodes.ALOAD, i)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.MATCHER,
                "resolveBinding",
                "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                false
            )
            mv.visitVarInsn(Opcodes.ASTORE, i)
        }
        val label = Label()
        emitBooleanExpr(mv, cond, label)
        mv.visitLabel(label)
        mv.visitInsn(Opcodes.ICONST_1)
        mv.visitJumpInsn(Opcodes.IF_ICMPNE, elseLabel)
    }

    /**
     * Extract this branch's destructured bindings into fresh local slots registered in
     * [destructuredLocals]; returns the previous map for [restoreDestructuring].
     */
    private fun enterDestructuring(mv: LocalVariablesSorter, branch: MatchBranch): Map<String, Int> {
        val savedLocals = destructuredLocals.toMap()
        for (binding in branch.destructuredBindings) {
            val localSlot = mv.newLocal(Type.getObjectType("net/singularity/jetta/compiler/frontend/ir/Atom"))
                mv.visitVarInsn(Opcodes.ALOAD, binding.paramIndex)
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

        // A List (SeqType) body is flattened into the result.
        if (branch.body.type is SeqType) {
            mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "addAll", "(Ljava/util/Collection;)Z", true)
        } else {
            val bodyType = branch.body.type
            if (resultType is GroundedType && resultType.isGroundedValue() &&
                !(bodyType is GroundedType && bodyType.isGroundedValue())
            ) {
                // An Atom body (e.g. `$n` in `(= (ev (Lit $n)) $n)`) into a bag of primitives:
                // store the Grounded's boxed value.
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
            // The guards passed: suppress the non-reduction fallback, however many results
            // the body produced.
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
                // An Atom arg (e.g. a destructured `$v`) in a list of primitives: unwrap and
                // re-box to the element type, which the consuming map?/flat-map? lambda unboxes.
                emitAtom(mv, arg, null, false)
                unwrapGroundedToPrimitive(mv, elementType)
                emitBoxingIfNeeded(elementType)
            } else {
                // emitAtom, not emitLoad, so a destructured local loads from its slot.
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
     * Emit a grounded value arg as `new Grounded(box(value))`, for a primitive/String arg
     * reaching an Atom-typed parameter; same shape as the capture-into-quote path.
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
     * Coerce the value about to be returned (a body or if-arm) to this function's return type.
     * Scalar functions only; the multivalued path returns a List.
     *
     *  - reference return, primitive on the stack → wrap in a Grounded;
     *  - primitive return, reference on the stack → unwrap;
     *  - in a scalar-Match body, Int where Double is returned → widen;
     *  - otherwise nothing.
     */
    private fun coerceForReturn(atom: Atom) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        val bt = atom.type ?: return
        val rtIsValue = rt is GroundedType && rt.isGroundedValue()
        val btIsValue = bt is GroundedType && bt.isGroundedValue()
        // The real JVM shape, not the node's type: a lambda call typed Any/Atom may already be
        // unboxed to a primitive (see [stackShapeType]).
        val stackIsRef = stackShapeType(atom)?.isGroundedValue() != true
        when {
            !rtIsValue && btIsValue -> wrapValueOnStackInGrounded(bt as GroundedType)
            // A Bool goes through isTruthy, since the reference may be a Symbol, a
            // Grounded<Boolean> or a boxed Boolean; numbers through a Grounded unwrap.
            rtIsValue && stackIsRef ->
                if (rt == GroundedType.BOOLEAN) {
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC, RuntimeNames.JETTA_PROGRAM,
                        "isTruthy", "(Ljava/lang/Object;)Z", false
                    )
                } else {
                    unwrapGroundedToPrimitive(mv, rt as GroundedType)
                }
            // Only a scalar-Match body is known to leave a raw primitive here.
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
        // A void callee still leaves a value (null) for the consuming context.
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
            // A `True`/`False` literal into a primitive `Z` parameter.
            emitLoadBoolean(arg.name == "True")
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression && isForcedHeldParam(arg)) {
            // `(__force $x)` into a slot the callee also holds unevaluated: pass the term `$x`.
            emitAtom(mv, arg.atoms[1], null, false)
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression) {
            // A fully-inert Atom parameter (e.g. `get-type`): quote the term structurally, with no
            // nested call evaluated, so `(get-type (drop (Cons 1 Nil)))` types the application.
            //
            // And no inert type check: the callee must see the term as written, not its
            // `(Error … (BadArgType …))`. The reference answers `[]` for
            // `!(get-type (Cons 5 (Cons "6" Nil)))` while the bare run is that error.
            emitQuote(mv, arg, typeCheck = false)
        } else if (index in jvmSymbol.templateAtomParams && arg is Expression && isTemplate(arg)) {
            // A user function's literal `Atom` parameter handed a template (a term with a variable
            // nothing in scope binds): quote it. A computable argument is still reduced, see
            // `JvmMethod.templateAtomParams`.
            emitQuote(mv, arg)
        } else if (jvmSymbol.isParameterAtomType(index) && arg is Symbol && arg.name.startsWith("&")) {
            // A space reference into an `Atom` parameter. Builtins take spaces as a bare String
            // (`Object` slot), but `Atom` is an interface, so the verifier would let a String in to
            // fail later. Pass the Symbol form, which `resolveSpaceName` also reads. `&self` is
            // resolved here to this module's space, not to whichever program is running.
            emitQuote(mv, Symbol(if (arg.name == Predefined.SELF) moduleSpaceName else arg.name))
        } else if (jvmSymbol.isParameterAtomType(index) && argType is GroundedType && argType.isGroundedValue()) {
            // A grounded value (literal or computed, `(g (+ 1 $x))`) into an `Atom` parameter is
            // evaluated and wrapped in a Grounded. The descriptor's `Atom` is also the erasure of
            // every unknown type (`Number`, `Nat`, …), so reducing is right except for a parameter
            // declared literally `Atom`; inert builtins are handled above.
            emitGroundedValueArg(mv, arg, argType)
        } else {
            emitAtom(mv, arg, null, false, jvmSymbol.doesParameterHaveAnyType(index))
            narrowArgumentToExpression(mv, jvmSymbol, index, argType)
            unwrapArgumentToPrimitive(mv, jvmSymbol, index, argType)
        }
    }

    /**
     * Unwrap an `Atom`-typed argument (e.g. a pattern-bound `$it1`) passed to a primitive
     * parameter, the way an `Any` slot is read.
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
     * `CHECKCAST` an argument whose static type is the erased `Atom`/`Object` to an `Expression`
     * parameter, e.g. a `$tail` destructured from `(($pattern $template) $tail)`; the verifier
     * would reject the call otherwise. A grounded value is a genuine type error and a `SeqType`
     * a different bridge, so both are left alone.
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
     * A name several visible modules define: invoke every owner and collect one bag, as the
     * reference unions all `(= …)` rules of a name. The owners share [primary]'s descriptor and
     * are scalar (`Context.visibleAlternativeOwners`). Arguments are evaluated once, into locals,
     * so an effectful argument is not repeated per owner.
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

    /** Box the primitive on top of the stack by its JVM [type]; a reference is left alone. */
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
     * Inline lambda application `((\\ params body) args)`, the shape every `let` desugars to:
     * create the `JettaFunction` (indy), pack the args into an `Object[]`, call `apply`.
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
                // A value bound to an `Atom` lambda parameter (`(let* (($X $N)) …)` over an `Int`)
                // must arrive as an Atom.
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
     * Variable-headed application with no static ArrowType, dispatched through the
     * [net.singularity.jetta.runtime.functions.JettaCallSite] bootstrap: a compiled lambda
     * head is applied, anything else is reduced by space rules or left inert.
     */
    private fun emitDispatchCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val slot = destructuredLocals[variable.name]
        if (slot != null) {
            mv.visitVarInsn(Opcodes.ALOAD, slot)
        } else {
            emitLoadVar(mv, variable, function.params)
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
     * Dispatch `(head args…)` whose head is not a callable slot: an Expression head (the curried
     * `(((curry +) 2) 3)`) or `=` in a value position. Like [emitDispatchCall], but the head is
     * built as an Atom; at runtime JettaCallSite rewrites the whole term by space `(= …)` rules
     * or returns it inert.
     */
    private fun emitExpressionHeadDispatchCall(mv: LocalVariablesSorter, atom: Expression) {
        val head = atom.atoms.first()
        val arguments = atom.atoms.drop(1)
        // A resolved single-valued head call is evaluated: its effects must run (the hide idiom
        // `((add-atom …) (add-atom …))`), and its value may be what makes the term a redex
        // (`((is-socrates) Human)` with `(= (is-socrates) (curry-a is Socrates))`). Any other
        // head (unresolved, or multivalued) is quoted, with nested scalar calls evaluated.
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
     * The declaration is only a promise: the verifier treats the `JettaFunction` interface as
     * `Object`, and ordinary MeTTa passes non-functions there, e.g. `(fmap (curry-a + 2) …)` hands
     * an inert curried term to an arrow parameter. So a real `JettaFunction` takes the interface
     * call and anything else goes through the JettaCallSite dispatcher, as in [emitDispatchCall].
     * Both arms return `Object` and share the trailing unbox to the arrow's return type.
     */
    private fun emitLambdaCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val index = function.getParameterIndex(variable)
        if (index < 0) throw IllegalArgumentException(variable.toString())
        val arrowType = variable.type as ArrowType
        // Pack the arguments once, into a local both arms read.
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
            // Reference returns (including ArrowType) share ARETURN.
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
     * Return-side twin of [narrowArgumentToExpression]: `CHECKCAST` a body statically typed
     * `Atom`/`Any` under a declared `Expression` return (e.g. stdlib's `cdr-atom`), or the
     * method fails verification.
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
     * Whether [atom] is the compiler's internal `(quote X)` (the `Special`), which asks for `X` as
     * data rather than being a pattern. A `quote` Symbol is the source-level constructor and stays
     * data, so a rule pattern `(quote $atom)` is an ordinary pattern.
     */
    private fun isQuoteForm(atom: Atom): Boolean {
        val head = (atom as? Expression)?.atoms?.firstOrNull() ?: return false
        return (head as? Special)?.value == Predefined.QUOTE
    }

    /**
     * Whether [atom] is a template here: it mentions a variable that is neither a parameter nor a
     * destructured local, so it cannot be computed (`(> $v 1)` in `filter-atom`, as opposed to
     * `(add-atom &kb (Green $x))` with `$x` bound). Same rule as `JettaJit.eval`.
     */
    private fun isTemplate(atom: Atom): Boolean = when (atom) {
        is Variable ->
            destructuredLocals[atom.name] == null && function.params.none { it.name == atom.name }
        is Expression -> atom.atoms.any { isTemplate(it) }
        else -> false
    }

    /**
     * The primitive type a comparison operates on, or null for a structural comparison. If either
     * operand is statically primitive, the other (an Atom at runtime) is unwrapped to it (see
     * [coerceComparisonOperand]): `(== $k 0)` compares grounded values.
     */
    private fun numericCompareType(left: Atom, right: Atom): GroundedType? = when {
        // An unreduced operand is an Expression at runtime: `(== 4 (+ ln 2))` compares
        // structurally. An Atom-typed call (`(== (foo) 5)`) still yields a number.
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
     * Arguments of [atom] that may be an `(Error … (BadArgType …))` at run time: unreducible
     * arithmetic with a Symbol operand, decided by `:` facts (see [emitInertArithmeticWithTypeCheck]).
     */
    private fun runtimeErrorableOperands(atom: Expression): List<Expression> =
        atom.atoms.drop(1).filterIsInstance<Expression>().filter { operand ->
            isInertArithmetic(operand) && operand.atoms.drop(1).any { it is Symbol }
        }

    /**
     * Whether an ordering comparison (`<`/`>`/`<=`/`>=`) uses double opcodes: when either operand
     * is statically Double, or neither is statically primitive (Atoms holding a number of either
     * kind, which `doubleValue()` compares exactly; `int` would truncate `0.8`).
     */
    private fun orderingUsesDouble(left: Atom, right: Atom): Boolean =
        numericCompareType(left, right).let { it == null || it == GroundedType.DOUBLE }

    /** Coerce a reference operand (Atom/Any) to the primitive [target] of the comparison. A
     *  Bool goes through isTruthy, which accepts a `True`/`False` Symbol or a Grounded<Boolean>;
     *  numbers are unwrapped. */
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
                // An `Any` slot may hold a bare box as well as a Grounded.
                unwrapReferenceToPrimitive(mv, target)
            } else {
                unwrapGroundedToPrimitive(mv, target)
            }
        }
    }

    /**
     * The [GroundedType] `emitAtom(operand, doReturn=false)` actually leaves on the stack, which
     * is not always `operand.type`: [emitLambdaCall] and [emitInlineLambdaCall] unbox to the
     * arrow's/lambda's return type even when the node is typed `Any`/`Atom`. Must mirror the
     * value-shaping in [emitAtom].
     */
    private fun stackShapeType(operand: Atom): GroundedType? {
        if (operand is Expression) {
            // A multivalued call leaves a `List` whatever its element type says.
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
        // Push one operand of a primitive comparison. A `True`/`False` literal in a Bool
        // comparison (e.g. `(= (ift True $then) …)` lowered to `(== $param True)`) loads the
        // primitive constant directly.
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

        // Reduce a value operand (not a comparison or logical form) to the int 0/1 the
        // surrounding IF_ICMP expects, through isTruthy, which accepts a True/False Symbol, a
        // Grounded<Boolean> or a boxed primitive. Falls through to the caller's `exit` label.
        fun pushValueAsCondition(operand: Atom) {
            emitAtom(mv, operand, null, false)
            // Re-box by the real stack shape: isTruthy(Object) needs a reference.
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

        // Push an operand for a structural (`Object.equals`) comparison: a primitive (the `4` in
        // `(== 4 (+ ln 2))`) is wrapped into its Grounded atom.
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

        fun emitDoubleCompare(left: Atom, right: Atom, branchOpcode: Int) {
            val labelTrue = Label()

            emitAtom(mv, left, null, false)
            coerceComparisonOperand(mv, stackShapeType(left), GroundedType.DOUBLE)
            emitAtom(mv, right, null, false)
            coerceComparisonOperand(mv, stackShapeType(right), GroundedType.DOUBLE)

            mv.visitInsn(Opcodes.DCMPG)
            mv.visitJumpInsn(branchOpcode, labelTrue)

            mv.visitInsn(Opcodes.ICONST_0)
            mv.visitJumpInsn(Opcodes.GOTO, exit)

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
                            emitDoubleCompare(left, right, Opcodes.IFEQ)
                        } else if (cmp == GroundedType.INT || cmp == GroundedType.BOOLEAN) {
                            emitIntComparison(left, right, Opcodes.IF_ICMPNE, cmp)
                        } else {
                            // Reference operands. A right side with variables is a pattern:
                            // `(== $var0 (And $a $b))` matches `(And X Y)`. A `(quote X)` right
                            // side is data, not a pattern, so both sides of
                            // `(== (quote $a) (quote $b))` mean the same thing.
                            if (right is Expression && containsVariable(right) && !isQuoteForm(right)) {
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
                            emitDoubleCompare(left, right, Opcodes.IFNE)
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
                            emitDoubleCompare(left, right, Opcodes.IFGT)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPLE)
                        }
                    }

                    Predefined.COND_LT -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleCompare(left, right, Opcodes.IFLT)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPGE)
                        }
                    }

                    Predefined.COND_GE -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleCompare(left, right, Opcodes.IFGE)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPLT)
                        }
                    }

                    Predefined.COND_LE -> {
                        if (orderingUsesDouble(left, right!!)) {
                            emitDoubleCompare(left, right, Opcodes.IFLE)
                        } else {
                            emitIntComparison(left, right, Opcodes.IF_ICMPGT)
                        }
                    }

                    // Any other form as a condition (`(is-var $x)`, a nested `if`): evaluate it
                    // and test truthiness.
                    else -> pushValueAsCondition(expr)
                }
            }

            // A literal condition (`(if True …)`) is the int 0/1 constant.
            is Symbol -> when (expr.name) {
                "True" -> mv.visitInsn(Opcodes.ICONST_1)
                "False" -> mv.visitInsn(Opcodes.ICONST_0)
                else -> pushValueAsCondition(expr)
            }

            is Grounded<*> -> if (expr.value is Boolean) {
                emitLoadBoolean(expr.value as Boolean)
            } else {
                pushValueAsCondition(expr)
            }

            // A value operand, e.g. a Variable holding True.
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
        // A value-producing if (neither return nor outer exit) needs a join after the else.
        val joinLabel = if (!doReturn && exit == null) Label() else null
        // At a join, arms leaving a primitive and a reference (e.g. `(if cond then)` with the
        // synthesized `()` else) are homogenized by wrapping the primitive in a Grounded.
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
        // Arithmetic over an Atom-valued operand (`(+ (foo) (bar))`): unwrap it to the number.
        if ((type == GroundedType.ATOM || type == GroundedType.ANY) &&
            requiredType is GroundedType && requiredType.isGroundedValue()
        ) {
            // An `Any` slot may hold a bare box as well as a Grounded; an `Atom` slot holds
            // an Atom, so it keeps the direct unwrap.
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
     * For grounded arithmetic with a `String` operand, the `(Error <atom> (BadArgType <pos> Number
     * String))` to emit in its place (`pos` 1-based), else null. Mirrors the resolver's
     * `Context.hasGroundedArithmeticTypeError`; consulted only for nodes typed `ATOM`.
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

    /** The MeTTa type name hyperon uses in a `BadArgType`; the numeric tower is `Number`. */
    private fun mettaTypeName(t: Atom?): String = when (t) {
        GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE -> "Number"
        GroundedType.STRING -> "String"
        GroundedType.BOOLEAN -> "Bool"
        else -> "%Undefined%"
    }

    /**
     * The `(Error <call> (BadArgType <pos> <exp> <act>))` for a mistyped `==`/`!=`, or null.
     * `==` is `(-> $t $t Bool)`, so `$t` binds to the first operand's type, left to right as in
     * hyperon: `(== 5 "S")` gives `(BadArgType 2 Number String)`.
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
     * The `(Error …)` of the first direct argument of an inert application that is a statically
     * known grounded type error (`(f (+ 5 "S"))`), or null. Errors are absorbing in hyperon, so
     * it becomes the application's value. Covers the shapes [groundedArithmeticError] and
     * [comparisonBadArgType] recognise.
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
     * Whether a structural `==`/`!=` needs a runtime type check (custom types are `:` facts):
     * only when the module declares types, neither operand is a Variable, and the comparison is
     * not numeric/Bool.
     */
    private fun needsRuntimeComparisonTypeCheck(operands: List<Atom>): Boolean =
        declaredTypeNames.isNotEmpty() &&
            operands.size == 2 &&
            operands.none { it is Variable } &&
            numericCompareType(operands[0], operands[1]) == null

    /**
     * A value-position structural `==`/`!=` guarded by `JettaProgram.typeCheckError`: a non-null
     * `(Error …)` is the value, null falls through to the Bool comparison. Both edges leave one
     * Atom. Only for `doReturn == false`; jumps to [exit] if given.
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
        mv.visitJumpInsn(Opcodes.GOTO, join) // the Error atom on the stack IS the result
        mv.visitLabel(wellTyped)
        mv.visitInsn(Opcodes.POP) // drop the null
        // Wrap the primitive Bool so both edges into [join] carry an Atom; the caller returns
        // before emitAtom's own boxing.
        emitIf(mv, listOf(atom, Grounded(true), Grounded(false)), null, false)
        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
        mv.visitLabel(join)
        if (exit != null) mv.visitJumpInsn(Opcodes.GOTO, exit)
    }

    /**
     * Errors are absorbing: a comparison whose operand is an `(Error …)` is that error. Unlike
     * [firstStaticArgError], the verdict depends on `:` facts in the space, so `(== 4 (+ ln 2))` is
     * `False` above `(: ln LN)` and the operand's error below it. Each errorable operand is checked
     * via [net.singularity.jetta.runtime.JettaProgram.typeCheckError]; the first non-null answer is
     * the result. Value position only; the Bool edge is wrapped so both edges carry an Atom.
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
     * `(change-state! <state> <value>)` guarded by a type check of the surface form: writing a
     * value of another type than the state's answers `(Error <application as written>
     * (BadArgType 2 …))` and skips the write. Well-typed writes make the ordinary call.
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

    /**
     * Unreducible arithmetic with a Symbol operand: `(Error … (BadArgType …))` when the symbol's
     * declared type is non-numeric, else the inert form. Decided at runtime, since `:` facts are
     * read under the run's watermark: `(+ ln 2)` is unreduced above `(: ln LN)`, an error below.
     */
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
        for (i in 2..<arguments.size) {
            emitAtom(mv, arguments[i], null, false)
            castIfNeeded(mv, arguments[i].type(), type)
            operation()
        }
        if (doReturn) {
            boxPrimitiveForReferenceReturn(type)
            emitReturn(mv)
        }
    }

    /**
     * Wrap a returned arithmetic primitive in a `Grounded` when the function returns a reference
     * (e.g. the lift `(\ ($v:Atom) (+ $v 1))`). The arithmetic paths return without reaching
     * [coerceForReturn], so this mirrors its wrapping branch.
     */
    private fun boxPrimitiveForReferenceReturn(type: GroundedType) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        if (rt is GroundedType && rt.isGroundedValue()) return
        if (!type.isGroundedValue()) return
        wrapValueOnStackInGrounded(type)
    }

    companion object {
        /** Grounded arithmetic heads, whose result is a number. */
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