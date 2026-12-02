package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Label
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.commons.LocalVariablesSorter

/** Grounded operators: conditions and comparisons (`emitBooleanExpr`), `if`, and arithmetic. */
internal class OperatorEmitter(scope: EmitScope) : EmitScope by scope {

    /**
     * The primitive type a comparison operates on, or null for a structural comparison. If either
     * operand is statically primitive, the other (an Atom at runtime) is unwrapped to it (see
     * [coerceComparisonOperand]): `(== $k 0)` compares grounded values.
     */
    internal fun numericCompareType(left: Atom, right: Atom): GroundedType? = when {
        // An unreduced operand is an Expression at runtime: `(== 4 (+ ln 2))` compares
        // structurally. An Atom-typed call (`(== (foo) 5)`) still yields a number.
        isInertArithmetic(left) || isInertArithmetic(right) -> null
        left.type == GroundedType.NUMBER || right.type == GroundedType.NUMBER -> GroundedType.NUMBER
        left.type == GroundedType.DOUBLE || right.type == GroundedType.DOUBLE -> GroundedType.DOUBLE
        left.type == GroundedType.LONG || right.type == GroundedType.LONG -> GroundedType.LONG
        left.type == GroundedType.INT || right.type == GroundedType.INT -> GroundedType.INT
        left.type == GroundedType.BOOLEAN || right.type == GroundedType.BOOLEAN -> GroundedType.BOOLEAN
        else -> null
    }

    /** An arithmetic form the resolver could not compute (an unreducible operand), so it is data:
     *  arithmetic head, `ATOM` type and no resolved callee. Counterpart of [ValueEmitter.isGroundedArithmetic]. */
    private fun isInertArithmetic(atom: Atom): Boolean =
        atom is Expression && atom.type == GroundedType.ATOM && atom.resolved == null &&
            (atom.atoms.firstOrNull() as? Special)?.value in Predefined.ARITHMETIC_OPS

    /**
     * Arguments of [atom] that may be an `(Error … (BadArgType …))` at run time: unreducible
     * arithmetic with a Symbol operand, decided by `:` facts (see [TypeGuardEmitter.emitInertArithmeticWithTypeCheck]).
     */
    internal fun runtimeErrorableOperands(atom: Expression): List<Expression> =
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
        // An integer beside a Double: `(> 1.5 1)` compares as doubles.
        if (target == GroundedType.DOUBLE && actual == GroundedType.INT) {
            mv.visitInsn(Opcodes.I2D)
            return
        }
        if (target == GroundedType.DOUBLE && actual == GroundedType.LONG) {
            mv.visitInsn(Opcodes.L2D)
            return
        }
        // An int beside a long: `(== 3 3L)` compares as longs.
        if (target == GroundedType.LONG && actual == GroundedType.INT) {
            mv.visitInsn(Opcodes.I2L)
            return
        }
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

    internal fun emitBooleanExpr(mv: LocalVariablesSorter, expr: Atom, exit: Label) {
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

        /** Both operands as numbers of unknown kind, compared by the runtime (`Numbers.<op>`). */
        fun emitNumberCompare(left: Atom, right: Atom, op: String) {
            for (operand in listOf(left, right)) {
                emitAtom(mv, operand, null, false)
                emitNumberConversion(mv, stackShapeType(operand), GroundedType.NUMBER)
            }
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC, RuntimeNames.NUMBERS, op, "(Ljava/lang/Object;Ljava/lang/Object;)Z", false
            )
        }

        fun emitAtomEquals(left: Atom, right: Atom) {
            pushComparisonOperandAsAtom(left)
            pushComparisonOperandAsAtom(right)
            mv.visitMethodInsn(Opcodes.INVOKEVIRTUAL, "java/lang/Object", "equals", "(Ljava/lang/Object;)Z", false)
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

        /** A two-slot comparison ([type] is DOUBLE or LONG): `xCMP` to -1/0/1, then [branchOpcode] on it. */
        fun emitWideCompare(left: Atom, right: Atom, branchOpcode: Int, type: GroundedType) {
            val labelTrue = Label()

            emitAtom(mv, left, null, false)
            coerceComparisonOperand(mv, stackShapeType(left), type)
            emitAtom(mv, right, null, false)
            coerceComparisonOperand(mv, stackShapeType(right), type)

            // NaN compares false under every ordering: DCMPG answers 1 for it, which `>`/`>=`
            // would take as true, so those use DCMPL (-1). `<`/`<=` and `==`/`!=` are right with
            // DCMPG.
            mv.visitInsn(
                when {
                    type == GroundedType.LONG -> Opcodes.LCMP
                    branchOpcode == Opcodes.IFGT || branchOpcode == Opcodes.IFGE -> Opcodes.DCMPL
                    else -> Opcodes.DCMPG
                }
            )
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
                        if (cmp == GroundedType.NUMBER) {
                            emitNumberCompare(left, right, "eq")
                        } else if (cmp == GroundedType.DOUBLE || cmp == GroundedType.LONG) {
                            emitWideCompare(left, right, Opcodes.IFEQ, cmp)
                        } else if (cmp == GroundedType.INT || cmp == GroundedType.BOOLEAN) {
                            emitIntComparison(left, right, Opcodes.IF_ICMPNE, cmp)
                        } else {
                            // Reference operands. A right side with variables is a pattern:
                            // `(== $var0 (And $a $b))` matches `(And X Y)`. A `(quote X)` right
                            // side is data, not a pattern, so both sides of
                            // `(== (quote $a) (quote $b))` mean the same thing.
                            if (right is Expression && right.hasVariable() && !values.isQuoteForm(right)) {
                                emitAtom(mv, left, null, false)
                                // a PATTERN, not an application: it is not type-checked
                                values.emitQuote(mv, right, typeCheck = false)
                                mv.visitMethodInsn(
                                    Opcodes.INVOKESTATIC,
                                    RuntimeNames.MATCHER,
                                    "structuralMatch",
                                    "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Z",
                                    false
                                )
                            } else {
                                emitAtomEquals(left, right)
                            }
                            // equals()/structuralMatch() returns boolean (0 or 1)
                        }
                    }

                    Predefined.COND_NEQ -> {
                        val cmp = numericCompareType(left, right!!)
                        if (cmp == GroundedType.NUMBER) {
                            mv.visitInsn(Opcodes.ICONST_1)
                            emitNumberCompare(left, right, "eq")
                            mv.visitInsn(Opcodes.ISUB)
                        } else if (cmp == GroundedType.DOUBLE || cmp == GroundedType.LONG) {
                            emitWideCompare(left, right, Opcodes.IFNE, cmp)
                        } else if (cmp == GroundedType.INT || cmp == GroundedType.BOOLEAN) {
                            emitIntComparison(left, right, Opcodes.IF_ICMPEQ, cmp)
                        } else {
                            // Reference types — use !Object.equals()
                            emitAtomEquals(left, right)
                            // Invert: 1 - equals_result
                            mv.visitInsn(Opcodes.ICONST_1)
                            mv.visitInsn(Opcodes.SWAP)
                            mv.visitInsn(Opcodes.ISUB)
                        }
                    }

                    Predefined.COND_GT, Predefined.COND_LT, Predefined.COND_GE, Predefined.COND_LE -> {
                        val (wideJump, intInverseJump) = ORDERING_JUMPS.getValue((op as Special).value)
                        if (numericCompareType(left, right!!) == GroundedType.NUMBER) {
                            emitNumberCompare(left, right, NUMBER_ORDERINGS.getValue(op.value))
                        } else if (orderingUsesDouble(left, right)) {
                            emitWideCompare(left, right, wideJump, GroundedType.DOUBLE)
                        } else if (numericCompareType(left, right) == GroundedType.LONG) {
                            emitWideCompare(left, right, wideJump, GroundedType.LONG)
                        } else {
                            emitIntComparison(left, right, intInverseJump)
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

    internal fun emitIf(
        mv: LocalVariablesSorter, arguments: List<Atom>, exit: Label?, doReturn: Boolean, resultType: Atom? = null,
    ) {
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
        // Arms of two numeric kinds meet in their join: `(if c $n 1)` over an Int `$n` is a Long.
        fun joinArm(armType: Atom?) {
            if (joinLabel == null || armType == resultType) return
            if (!emitPrimitiveNumberConversion(mv, armType, resultType) &&
                resultType == GroundedType.NUMBER && armType.primitiveJvmType() != null
            ) emitNumberConversion(mv, armType, resultType)
        }
        val numericJoin = resultType == GroundedType.NUMBER ||
            (resultType is GroundedType && resultType.isGroundedValue() && thenPrim != null && elsePrim != null)
        emitAtom(mv, thenExpr, exit, doReturn)
        if (numericJoin) joinArm(thenPrim ?: stackShapeType(thenExpr))
        else if (homogenize && thenPrim != null) wrapValueOnStackInGrounded(thenPrim)
        if (joinLabel != null) mv.visitJumpInsn(Opcodes.GOTO, joinLabel)
        mv.visitLabel(elseLabel)
        emitAtom(mv, elseExpr, exit, doReturn)
        if (numericJoin) joinArm(elsePrim ?: stackShapeType(elseExpr))
        else if (homogenize && elsePrim != null) wrapValueOnStackInGrounded(elsePrim)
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
        if (emitNumberConversion(mv, type, requiredType)) return
        if (emitPrimitiveNumberConversion(mv, type, requiredType)) return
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

    /**
     * A grounded arithmetic operator over [arguments], each cast to [type] and folded left to right:
     * `(+ a b c)` is `(a + b) + c`.
     */
    internal fun emitArithmetics(
        mv: LocalVariablesSorter,
        op: String,
        arguments: List<Atom>,
        type: GroundedType,
        doReturn: Boolean
    ) {
        if (type == GroundedType.NUMBER) return emitNumberArithmetics(mv, op, arguments, doReturn)
        // Integer `/` and `%` go through the runtime, which answers a zero divisor with the
        // reference's `(Error (/ a 0) DivisionByZero)` instead of an ArithmeticException.
        val checkedDivision = (op == Predefined.DIVIDE || op == Predefined.MOD) &&
            (type == GroundedType.INT || type == GroundedType.LONG)
        val opcode = if (checkedDivision) 0 else arithmeticOpcode(op, type)
        arguments.forEachIndexed { i, arg ->
            emitAtom(mv, arg, null, false)
            castIfNeeded(mv, arg.type(), type)
            if (i > 0) {
                if (checkedDivision) {
                    val d = if (type == GroundedType.INT) "I" else "J"
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC, RuntimeNames.NUMBERS,
                        if (op == Predefined.DIVIDE) "quotient" else "remainder", "($d$d)$d", false
                    )
                } else mv.visitInsn(opcode)
            }
        }
        if (doReturn) {
            val rt = function.returnType
            if ((function as? FunctionDefinition)?.isMultivalued() != true) emitPrimitiveNumberConversion(mv, type, rt)
            boxPrimitiveForReferenceReturn(type)
            emitReturn(mv)
        }
    }

    /**
     * Arithmetic over a number of unknown kind: every operand boxed to `Number`, folded left to
     * right by the runtime (`Numbers.plus` …), which promotes, keeps integers 64-bit and leaves a
     * non-number inert.
     */
    private fun emitNumberArithmetics(mv: LocalVariablesSorter, op: String, arguments: List<Atom>, doReturn: Boolean) {
        val method = NUMBER_ARITHMETIC[op] ?: TODO("Not implemented $op over Number")
        arguments.forEachIndexed { i, arg ->
            emitAtom(mv, arg, null, false)
            emitNumberConversion(mv, stackShapeType(arg), GroundedType.NUMBER)
            if (i > 0) {
                mv.visitMethodInsn(
                    Opcodes.INVOKESTATIC, RuntimeNames.NUMBERS, method,
                    "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", false
                )
            }
        }
        if (doReturn) {
            if ((function as? FunctionDefinition)?.isMultivalued() != true) {
                emitNumberConversion(mv, GroundedType.NUMBER, function.returnType)
            }
            emitReturn(mv)
        }
    }

    private fun arithmeticOpcode(op: String, type: GroundedType): Int = when (type) {
        GroundedType.INT -> when (op) {
            Predefined.PLUS -> Opcodes.IADD
            Predefined.MINUS -> Opcodes.ISUB
            Predefined.TIMES -> Opcodes.IMUL
            Predefined.DIV -> Opcodes.IDIV
            Predefined.MOD -> Opcodes.IREM
            else -> TODO("Not implemented $op over $type")
        }
        GroundedType.LONG -> when (op) {
            Predefined.PLUS -> Opcodes.LADD
            Predefined.MINUS -> Opcodes.LSUB
            Predefined.TIMES -> Opcodes.LMUL
            Predefined.DIV -> Opcodes.LDIV
            Predefined.MOD -> Opcodes.LREM
            else -> TODO("Not implemented $op over $type")
        }
        GroundedType.DOUBLE -> when (op) {
            Predefined.PLUS -> Opcodes.DADD
            Predefined.MINUS -> Opcodes.DSUB
            Predefined.TIMES -> Opcodes.DMUL
            Predefined.DIVIDE -> Opcodes.DDIV
            Predefined.MOD -> Opcodes.DREM
            else -> TODO("Not implemented $op over $type")
        }
        else -> TODO("Not implemented $op over $type")
    }

    companion object {
        /** Runtime method of each arithmetic operator over [GroundedType.NUMBER]. */
        private val NUMBER_ARITHMETIC = mapOf(
            Predefined.PLUS to "plus", Predefined.MINUS to "minus", Predefined.TIMES to "times",
            Predefined.DIVIDE to "divide", Predefined.DIV to "divide", Predefined.MOD to "mod",
        )

        /** Runtime method of each ordering over [GroundedType.NUMBER]. */
        private val NUMBER_ORDERINGS = mapOf(
            Predefined.COND_GT to "gt", Predefined.COND_LT to "lt",
            Predefined.COND_GE to "ge", Predefined.COND_LE to "le",
        )

        /** Per ordering operator: the jump taken when a DOUBLE/LONG comparison holds, and when an INT one fails. */
        private val ORDERING_JUMPS = mapOf(
            Predefined.COND_GT to (Opcodes.IFGT to Opcodes.IF_ICMPLE),
            Predefined.COND_LT to (Opcodes.IFLT to Opcodes.IF_ICMPGE),
            Predefined.COND_GE to (Opcodes.IFGE to Opcodes.IF_ICMPLT),
            Predefined.COND_LE to (Opcodes.IFLE to Opcodes.IF_ICMPGT),
        )
    }
}
