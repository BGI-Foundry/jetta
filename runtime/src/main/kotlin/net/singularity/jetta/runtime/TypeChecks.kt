package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.runtime.functions.JettaCallSite
import net.singularity.jetta.runtime.functions.TypeEngine

/** `get-type`, `get-type-space`, and the eval-time `BadArgType` checks codegen calls. */
object TypeChecks {
    /**
     * `get-type <atom>` — the inferred MeTTa types of [atom] as a bag; empty when ill-typed.
     * The argument is unreduced (`Atom` meta-type), so `(+ 5 "4")` is type-checked, not
     * evaluated. Non-deterministic like the reference's; see [TypeEngine.inferTypes].
     */
    @JvmStatic
    fun `get-type`(atom: Atom): List<Atom> =
        // A `bind!` token denotes the atom it names, so `(get-type &state-token)` asks about
        // the state, not about an undeclared symbol.
        TypeEngine.inferTypes(States.derefDeep(atom), JettaProgram.selfAtoms())

    /**
     * `get-type-space <space> <atom>` — `get-type` against a named space. Unlike
     * [JettaProgram.selfAtoms] the run watermark does not apply: ordering is a property of the
     * running module, and a named space is read whole.
     */
    @JvmStatic
    fun `get-type-space`(space: Any?, atom: Atom): List<Atom> {
        val atoms = Spaces.spaceOf(space).getAtoms()
        val t = TypeEngine.inferType(States.derefDeep(atom), atoms)
        return if (t == null) emptyList() else listOf(t)
    }

    /**
     * `(get-type <atom> <space>)` — every type of [atom] in [space], the reference's grounded
     * `get-type` called with its space argument (reached only through the runtime evaluator, as in
     * the reference only `eval` calls it so). `&self` is read through the run watermark like
     * [`get-type`].
     */
    internal fun getTypesIn(space: Any?, atom: Atom): List<Atom> {
        val name = Spaces.resolveSpaceName(space)
        if (name == JettaProgram.selfSpaceName) return `get-type`(atom)
        return TypeEngine.inferTypes(States.derefDeep(atom), Spaces.spaceOf(name).getAtoms())
    }

    /**
     * Eval-time type check for a user-function application. [callExpr] is the `(f arg…)` the
     * generated prologue rebuilt via [JettaCallSite.nonReduced]. Returns
     * `(Error <callExpr> (BadArgType pos expected actual))` when an argument does not match
     * `f`'s declared arrow, or `null` when it is well-typed, gradually typed, or `f` has no
     * arrow `:` fact — then the caller proceeds to clause reduction.
     */
    @JvmStatic
    fun typeCheckError(callExpr: Atom): Atom? {
        // Check the DEREFERENCED form (a `bind!` token has the type of the atom it names) but
        // report the original: hyperon's error term echoes the expression as written.
        val err = TypeEngine.checkApp(States.derefDeep(callExpr), JettaProgram.selfAtoms()) ?: return null
        return TypeEngine.errorExpr(callExpr, err)
    }

    /**
     * Eval-time type check for an inert application — a term with no `=` rule and so no
     * [typeCheckError] prologue, like the data constructor `Cons` in `(Cons S (Cons Z Nil))`.
     * Returns the `(Error …)` term when mistyped, else [expr]. Typed `Expression` →
     * `Expression` so the caller's stack value keeps its type without a cast; both outcomes
     * are Expressions.
     */
    @JvmStatic
    fun typeCheckInert(expr: Expression): Expression =
        typeCheckError(expr) as? Expression ?: expr

    /**
     * An argument known only at run time arriving at a user function's `Expression` parameter
     * [position] (1-based) of [call]. A grounded value is the reference's
     * `(Error <call> (BadArgType <position> Expression <type>))`; the compiled slot cannot hold that
     * term, so it ends the program as a top-level error would ([MettaError]). Inside `collapse`
     * the reference would keep it as data — the one divergence. Anything else is cast as before.
     */
    @JvmStatic
    fun expressionArgument(value: Any?, call: Expression, position: Int): Expression {
        if (value is Expression) return value
        val actual = when ((value.bare() as? Grounded<*>)?.value) {
            is Number -> "Number"
            is String -> "String"
            is Boolean -> "Bool"
            else -> return value as Expression
        }
        val atoms = call.atoms.toMutableList()
        atoms[position] = value.bare() as Grounded<*>
        throw MettaError(
            Expression(
                Symbol(Errors.ERROR), Expression(atoms),
                Expression(Symbol("BadArgType"), Grounded(position), Symbol("Expression"), Symbol(actual)),
            )
        )
    }
}
