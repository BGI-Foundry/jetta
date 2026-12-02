package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * Loads and quoted terms: an atom as a value, or built as data (`emitQuote`), and the `seq` and
 * grounded-argument forms.
 */
internal class ValueEmitter(scope: EmitScope) : EmitScope by scope {
    internal fun emitLoad(mv: LocalVariablesSorter, atom: Atom) {
        when (atom) {
            is Grounded<*> -> {
                val value = atom.value
                when (value) {
                    // An integer literal is loaded in the kind the resolver gave it: a Long in an
                    // expression, an int where a declared `Int` takes it (narrowed only when it fits).
                    is Int, is Long -> when (atom.type) {
                        GroundedType.INT -> emitLoadInt((value as Number).toInt())
                        GroundedType.DOUBLE -> mv.visitLdcInsn((value as Number).toDouble())
                        else -> if (value is Int && atom.type != GroundedType.LONG) emitLoadInt(value)
                                else mv.visitLdcInsn((value as Number).toLong())
                    }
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
                        emitNewNameAtom(mv, SYMBOL_INTERNAL_NAME, atom.name)
                    }
                }
            }

            // A bare operator in a data position, e.g. `+` in `(get-type +)`: materialize the
            // `Special` object, as `emitQuote` does.
            is Special -> {
                emitNewNameAtom(mv, SPECIAL_INTERNAL_NAME, atom.value)
            }

            is ArrowType -> {
                // An arrow type used as a value becomes the `(-> …)` Expression, built by
                // the quote machinery.
                emitQuote(mv, Expression(listOf(Special(Predefined.ARROW)) + atom.types))
            }

            else -> TODO("Not implemented yet $atom")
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
        if (head.value !in Predefined.ARITHMETIC_OPS || type !is GroundedType || !type.isGroundedValue()) {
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
    internal fun emitQuote(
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
     * [TypeGuardEmitter.maybeEmitTypeCheckPrologue]; check it against the head's declared arrow here.
     * `TypeChecks.typeCheckInert` answers the `(Error …)` term or the term itself, an
     * `Expression` either way.
     */
    private fun maybeEmitInertTypeCheck(mv: LocalVariablesSorter, atom: Atom) {
        if (atom !is Expression) return
        val head = atom.atoms.firstOrNull() as? Symbol ?: return
        if (head.name !in declaredArrowNames) return
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.TYPE_CHECKS,
            "typeCheckInert",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Expression;)" +
                "Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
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
        if (atom.isQuoteForm()) {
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
                    // `(: fmap-i (-> (-> $a $b) …))`. [CallEmitter.emitLambdaCall] handles a compiled lambda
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
                        } else if (subType == GroundedType.NUMBER) {
                            // A number of unknown kind may be a raw box: its atom form.
                            emitNumberConversion(mv, subType, GroundedType.ATOM)
                        } else if (arrowHeadedCall) {
                            // The result's static type is the erased `Atom`, but it may be a boxed
                            // value; coerce it to an Atom before the `Atom[]` store.
                            mv.visitMethodInsn(
                                Opcodes.INVOKESTATIC,
                                RuntimeNames.JETTA_PROGRAM,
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
                emitNewNameAtom(mv, SYMBOL_INTERNAL_NAME, atom.name)
            }

            is Special -> {
                emitNewNameAtom(mv, SPECIAL_INTERNAL_NAME, atom.value)
            }

            is Grounded<*> -> {
                mv.visitTypeInsn(Opcodes.NEW, GROUNDED_INTERNAL_NAME)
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
                emitGroundedCtor(mv)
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
                    emitNewGrounded(mv) {
                        emitLoadVar(mv, param, function.params)
                        boxIfNeeded(mv, paramType)
                    }
                } else {
                    // A parameter, or a fresh Variable for a free pattern variable.
                    emitLoadVar(mv, atom, function.params)
                    if (paramType == GroundedType.ANY || paramType == GroundedType.NUMBER) {
                        // An `Any` slot is an unnarrowed `Object` (e.g. a space reference travels
                        // as a bare String), and a `Number` one may hold a raw number; coerce it to
                        // an Atom before the `Atom[]` store.
                        mv.visitMethodInsn(
                            Opcodes.INVOKESTATIC,
                            RuntimeNames.JETTA_PROGRAM,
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

    internal fun emitSeq(mv: LocalVariablesSorter, arguments: List<Atom>, type: Atom) {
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
            } else if (elementType != argType && elementType is GroundedType && elementType.isGroundedValue() &&
                stackShapeType(arg)?.isGroundedValue() == true
            ) {
                // An int among longs (`(seq $n 1)` over a declared Int `$n`): widened to the
                // element kind before boxing, or the `Long[]` store fails.
                emitAtom(mv, arg, null, false)
                emitPrimitiveNumberConversion(mv, stackShapeType(arg), elementType)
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
    internal fun emitGroundedValueArg(mv: LocalVariablesSorter, arg: Atom, type: GroundedType) {
        emitNewGrounded(mv) {
            emitAtom(mv, arg, null, false)
            emitBoxingIfNeeded(type)
        }
    }

    /** A `(__force $x)` that `FunctionRewriter.holdMetaParams` wrapped around a held parameter. */
    internal fun isForcedHeldParam(arg: Expression): Boolean =
        arg.atoms.size == 2 && arg.headName() == Predefined.FORCE && arg.atoms[1] is Variable &&
            arg.resolved != null

    /**
     * Whether [atom] is the compiler's internal `(quote X)` (the `Special`), which asks for `X` as
     * data rather than being a pattern. A `quote` Symbol is the source-level constructor and stays
     * data, so a rule pattern `(quote $atom)` is an ordinary pattern.
     */
    internal fun isQuoteForm(atom: Atom): Boolean = (atom as? Expression)?.atoms?.firstOrNull().isQuoteHead()
}
