package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Label
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * Eval-time type checks: the declared-function prologue, static BadArgType terms, and runtime-
 * checked comparisons, state writes and inert arithmetic.
 */
internal class TypeGuardEmitter(scope: EmitScope) : EmitScope by scope {
    /**
     * Eval-time `BadArgType` prologue for a `(: f (-> …))`-declared function: before any clause
     * matches, rebuild `(f arg…)` from the parameters and ask
     * [net.singularity.jetta.runtime.TypeChecks.typeCheckError]; a non-null `(Error …)` is
     * returned at once (`(Add S Z)` errors instead of reducing), null falls through.
     *
     * Emitted only for declared functions with all-`Atom` params and a scalar `Atom` return (a
     * primitive or List return slot cannot hold an Error atom). Skipped when every parameter is
     * declared literally as the meta-type `Atom`: `TypeEngine.checkApp` skips such parameters, so
     * the check could never fire. `param.type == ATOM` is only the JVM representation, to which
     * every unknown type erases; [FunctionDefinition.declaredAtomParams] holds the surface spelling.
     */
    internal fun maybeEmitTypeCheckPrologue(mv: LocalVariablesSorter) {
        val fn = function as? FunctionDefinition ?: return
        if (fn.name !in declaredTypeNames) return
        if (fn.isMultivalued() || fn.returnType != GroundedType.ATOM) return
        if (!fn.params.all { it.type == GroundedType.ATOM }) return
        if (fn.params.indices.all { it in fn.declaredAtomParams }) return

        mv.visitLdcInsn(fn.name)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_CALL_SITE,
            "nonReduced",
            "(Ljava/lang/String;[Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
            false,
        )
        emitTypeCheckErrorCall(mv)
        val cont = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, cont)
        // Non-null: the `(Error …)` atom is the call's result; emitReturn pops the frame.
        emitReturn(mv)
        mv.visitLabel(cont)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * For grounded arithmetic with a `String` operand, the `(Error <atom> (BadArgType <pos> Number
     * String))` to emit in its place (`pos` 1-based), else null. Mirrors the resolver's
     * `Context.hasGroundedArithmeticTypeError`; consulted only for nodes typed `ATOM`.
     */
    internal fun groundedArithmeticError(atom: Expression): Expression? {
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
        GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE, GroundedType.NUMBER -> "Number"
        GroundedType.STRING -> "String"
        GroundedType.BOOLEAN -> "Bool"
        else -> "%Undefined%"
    }

    /**
     * The `(Error <call> (BadArgType <pos> <exp> <act>))` for a mistyped `==`/`!=`, or null.
     * `==` is `(-> $t $t Bool)`, so `$t` binds to the first operand's type, left to right as in
     * hyperon: `(== 5 "S")` gives `(BadArgType 2 Number String)`.
     */
    internal fun comparisonBadArgType(atom: Expression): Expression? {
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
    internal fun firstStaticArgError(atom: Expression): Expression? {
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
    internal fun needsRuntimeComparisonTypeCheck(operands: List<Atom>): Boolean =
        declaredTypeNames.isNotEmpty() &&
            operands.size == 2 &&
            operands.none { it is Variable } &&
            operators.numericCompareType(operands[0], operands[1]) == null

    /** Calls `TypeChecks.typeCheckError` on the Atom on the stack: an `(Error …)` atom or null. */
    private fun emitTypeCheckErrorCall(mv: LocalVariablesSorter) {
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.TYPE_CHECKS,
            "typeCheckError",
            "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
            false,
        )
    }

    /**
     * Type-checks the surface form of [term] at runtime: an `(Error …)` answer is left on the stack
     * and jumps to [join] as the result; a well-typed term falls through with the stack unchanged.
     */
    private fun emitTypeCheckOrJump(mv: LocalVariablesSorter, term: Atom, join: Label) {
        values.emitQuote(mv, term)
        emitTypeCheckErrorCall(mv)
        val wellTyped = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, wellTyped)
        mv.visitJumpInsn(Opcodes.GOTO, join)
        mv.visitLabel(wellTyped)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * A value-position `==`/`!=` guarded by runtime type checks of [checked] (the comparison itself,
     * or its errorable operands): the first `(Error …)` is the value, otherwise the Bool comparison,
     * wrapped so both edges carry an Atom. Errors are absorbing, and the verdict depends on `:` facts
     * in the space, so `(== 4 (+ ln 2))` is `False` above `(: ln LN)` and the operand's error below
     * it. Jumps to [exit] if given.
     */
    internal fun emitComparisonWithTypeCheck(
        mv: LocalVariablesSorter,
        atom: Expression,
        checked: List<Expression>,
        exit: Label?,
    ) {
        val join = Label()
        checked.forEach { emitTypeCheckOrJump(mv, it, join) }
        operators.emitIf(mv, listOf(atom, Grounded(true), Grounded(false)), null, false)
        wrapValueOnStackInGrounded(GroundedType.BOOLEAN)
        mv.visitLabel(join)
        if (exit != null) mv.visitJumpInsn(Opcodes.GOTO, exit)
    }

    /** Is [atom] an application of the `change-state!` builtin (the one type-checked write)? */
    internal fun isStateWrite(atom: Expression): Boolean =
        atom.resolved?.jvmMethod?.name == CHANGE_STATE

    /**
     * `(change-state! <state> <value>)` guarded by a type check of the surface form: writing a
     * value of another type than the state's answers `(Error <application as written>
     * (BadArgType 2 …))` and skips the write. Well-typed writes make the ordinary call.
     */
    internal fun emitStateWriteWithTypeCheck(
        mv: LocalVariablesSorter,
        atom: Expression,
        name: String,
        arguments: List<Atom>,
    ) {
        val join = Label()
        emitTypeCheckOrJump(mv, atom, join)
        calls.emitCall(mv, name, arguments, atom.resolved)
        mv.visitLabel(join)
    }

    /**
     * Unreducible arithmetic with a Symbol operand: `(Error … (BadArgType …))` when the symbol's
     * declared type is non-numeric, else the inert form. Decided at runtime, since `:` facts are
     * read under the run's watermark: `(+ ln 2)` is unreduced above `(: ln LN)`, an error below.
     */
    internal fun emitInertArithmeticWithTypeCheck(mv: LocalVariablesSorter, atom: Expression) {
        val join = Label()
        emitTypeCheckOrJump(mv, atom, join)
        values.emitQuote(mv, atom)
        mv.visitLabel(join)
    }

    companion object {
        /** The `change-state!` builtin's runtime method name — the one type-checked state write. */
        private const val CHANGE_STATE = "change-state!"
    }
}
