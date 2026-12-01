package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Handle
import org.objectweb.asm.Label
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

class FunctionEmitter private constructor(private val context: EmitContext) : EmitScope by context {
    constructor(
        mv: LocalVariablesSorter,
        function: FunctionLike,
        moduleSpaceName: String,
        enclosingClassInternalName: String,
        declaredTypeNames: Set<String> = emptySet(),
        declaredArrowNames: Set<String> = emptySet(),
    ) : this(
        EmitContext(mv, function, moduleSpaceName, enclosingClassInternalName, declaredTypeNames, declaredArrowNames)
    )

    init {
        context.root = this
        context.values = ValueEmitter(context)
        context.calls = CallEmitter(context)
        context.operators = OperatorEmitter(context)
        context.matches = MatchEmitter(context)
        context.guards = TypeGuardEmitter(context)
    }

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
            guards.maybeEmitTypeCheckPrologue(mv)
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
        guards.maybeEmitTypeCheckPrologue(mv)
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

    override fun emitAtom(
        mv: LocalVariablesSorter,
        atom: Atom,
        exit: Label?,
        doReturn: Boolean,
        needBoxing: Boolean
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
                    values.emitQuote(mv, atom)
                    if (doReturn) mv.visitInsn(Opcodes.ARETURN)
                    return
                }
                // A grounded operator short of its operands is a partial application, i.e.
                // data; quote it so variable-head dispatch can complete it at runtime.
                if (atom.isMisappliedSpecial()) {
                    values.emitQuote(mv, atom)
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
                                val err = guards.groundedArithmeticError(atom)
                                when {
                                    err != null -> values.emitQuote(mv, err)
                                    // A symbol operand may have a declared type, and `:` facts live
                                    // in the space: `(+ ln 2)` is unreduced before `(: ln LN)` and
                                    // BadArgType after it, so decide at runtime.
                                    atom.atoms.drop(1).any { it is Symbol } ->
                                        guards.emitInertArithmeticWithTypeCheck(mv, atom)

                                    else -> values.emitQuote(mv, atom)
                                }
                            } else operators.emitArithmetics(mv, func.value, arguments, atom.type as GroundedType, doReturn)

                        // `/` is floating-point (over a Number of unknown kind the runtime decides);
                        // `div` always integer (Int or Long);
                        // `%`/`mod` follows its operands (the resolver types it Double when one is).
                        Predefined.DIVIDE -> operators.emitArithmetics(
                            mv, func.value, arguments,
                            if (atom.type == GroundedType.NUMBER) GroundedType.NUMBER else GroundedType.DOUBLE, doReturn
                        )
                        Predefined.DIV, Predefined.MOD ->
                            operators.emitArithmetics(mv, func.value, arguments, atom.type as? GroundedType ?: GroundedType.INT, doReturn)

                        Predefined.IF -> operators.emitIf(mv, arguments, exit, doReturn)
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

                        Predefined.SEQ -> values.emitSeq(mv, arguments, atom.type!!)
                        Predefined.MAP_ -> calls.emitCall(mv, Predefined.MAP_, arguments, atom.resolved)
                        Predefined.FLAT_MAP_ -> calls.emitCall(mv, Predefined.FLAT_MAP_, arguments, atom.resolved)
                        Predefined.QUOTE -> values.emitQuote(mv, arguments[0])
                        Predefined.PATTERN -> {
                            // A binary `(= a b)` in a value position (top-level rules were
                            // partitioned out by FunctionRewriter) is dispatched so a reflective
                            // rule like `(= (= $x $x) T)` can rewrite it; with no such rule it
                            // reduces to itself.
                            if (arguments.size == 2) {
                                calls.emitExpressionHeadDispatchCall(mv, atom)
                            } else {
                                values.emitQuote(mv, atom)
                            }
                        }
                        Predefined.ANNOTATION,
                        Predefined.TYPE,
                        Predefined.ARROW -> {
                            // `(@ doc …)` / `(: … …)` / `(-> …)` are inert data.
                            values.emitQuote(mv, atom)
                        }
                        Predefined.COND_EQ, Predefined.COND_NEQ -> when {
                            // The resolver types `==`/`!=` ATOM on a concrete numeric-vs-String
                            // mismatch: the value is `(Error <expr> (BadArgType …))`, not a Bool.
                            atom.type == GroundedType.ATOM ->
                                values.emitQuote(mv, guards.comparisonBadArgType(atom) ?: atom)

                            // An operand that is an unreducible arithmetic form may itself be an
                            // ill-typed application once a `:` declaration is in scope. Errors are
                            // absorbing, so surface it as the comparison's value instead of
                            // comparing a `(Error …)` atom against the other operand.
                            !doReturn && operators.runtimeErrorableOperands(atom).isNotEmpty() -> {
                                guards.emitComparisonWithTypeCheck(mv, atom, operators.runtimeErrorableOperands(atom), exit)
                                return
                            }

                            // Comparing custom-typed operands may be a BadArgType when their
                            // declared types don't unify; `:` facts live in the space, so check at
                            // runtime. Only in a value position, where an `(Error …)` and a
                            // `Grounded<Bool>` are interchangeable; the tail keeps the primitive.
                            !doReturn && guards.needsRuntimeComparisonTypeCheck(atom.atoms.drop(1)) -> {
                                guards.emitComparisonWithTypeCheck(mv, atom, listOf(atom), exit)
                                return
                            }

                            else -> operators.emitIf(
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
                                values.emitQuote(mv, atom)
                            } else {
                                operators.emitIf(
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
                            if (guards.isStateWrite(atom)) {
                                guards.emitStateWriteWithTypeCheck(mv, atom, func.name, arguments)
                            } else {
                                calls.emitCall(mv, func.name, arguments, atom.resolved)
                            }
                        } else {
                            // Errors are absorbing: an inert application with a statically-known
                            // argument error (`(f (+ 5 "S"))`) reduces to its first such error.
                            val argErr = guards.firstStaticArgError(atom)
                            if (argErr != null) {
                                values.emitQuote(mv, argErr)
                            } else {
                                // A data constructor like `(Cons …)`: quote it, but a constructor
                                // does not suppress reduction of its arguments, so nested calls
                                // are evaluated.
                                values.emitQuote(mv, atom, evalCalls = true)
                            }
                        }
                    }

                    is Variable -> {
                        if (func.type is ArrowType) {
                            calls.emitLambdaCall(mv, func, arguments)
                        } else {
                            // Variable head of unknown type: let JettaCallSite decide at runtime.
                            calls.emitDispatchCall(mv, func, arguments)
                        }
                    }

                    is Lambda -> calls.emitInlineLambdaCall(mv, func, arguments)

                    else -> {
                        // An Expression-headed form `((h …) a …)`, e.g. the curried
                        // `(((curry +) 2) 3)`, is dispatched through JettaCallSite so space rules
                        // can rewrite it; an inert tuple matches no rule and comes back unchanged.
                        // Any other head is quoted with its nested calls evaluated.
                        val headExpr = func as? Expression
                        if (headExpr != null) {
                            calls.emitExpressionHeadDispatchCall(mv, atom)
                        } else {
                            values.emitQuote(mv, atom, evalCalls = true)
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
                    append(")L").append(RuntimeNames.JETTA_FUNCTION).append(';')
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

            is Match -> matches.emitMatch(mv, atom)

            else -> {
                values.emitLoad(mv, atom)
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
}

internal fun emitPop(mv: LocalVariablesSorter) {
    mv.visitMethodInsn(
        Opcodes.INVOKESTATIC,
        RuntimeNames.MATCHER,
        "pop",
        "()V",
        false
    )
}