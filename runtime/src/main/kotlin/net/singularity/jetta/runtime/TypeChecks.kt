package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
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
}
