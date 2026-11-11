package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.compiler.frontend.ir.variableNames
import net.singularity.jetta.runtime.JettaProgram.UNIT_ATOM
import net.singularity.jetta.runtime.functions.JettaCallSite
import net.singularity.jetta.runtime.functions.ResidualStats
import net.singularity.jetta.runtime.functions.JettaFunction
import net.singularity.jetta.runtime.functions.TypeEngine

/**
 * The runtimes of the forms the rewriters lower onto calls: minimal MeTTa's `unify` and
 * `if-equal`, the pattern-`let`, and `__force`/`__reduce`, which evaluate a term at run time.
 */
object Evaluation {
    /**
     * `nop` — evaluate [value] for its effect and discard it, returning the unit atom `()`.
     * The argument is reduced at the call site, so `(nop (change-state! …))` runs the
     * mutation.
     */
    @Suppress("UNUSED_PARAMETER")
    @JvmStatic
    fun nop(value: Any?): Atom = UNIT_ATOM

    /**
     * `__force` — evaluate a term a meta-typed parameter received unevaluated, where the body
     * needs its value. `FunctionRewriter.forceHeldParams` wraps each value-position occurrence
     * of such a parameter in this call. Multivalued: every answer of the term's bag.
     */
    @JvmStatic
    fun __force(atom: Atom): List<Atom> {
        val term = atom.bare()
        if (ResidualStats.enabled) ResidualStats.hit("__force", term)
        if (term !is Expression) return listOf(term)
        return JettaCallSite.reduceTemplateBag(JettaProgram.selfSpaceName, term).map { answer ->
            val value = answer.bare()
            // The same eval-time BadArgType check a compiled data constructor makes.
            if (value is Expression) TypeChecks.typeCheckInert(value) else value
        }
    }

    /**
     * `__reduce` — the bag of a call whose head has no compiled definition, only rules that
     * reach the space at run time (`!(add-atom &self (= (g $x $y) (+ $x $y)))`, then `(g 3 4)`).
     * `FunctionRewriter` emits it around such a call; the arguments arrive evaluated, and the
     * rules the space holds now answer. With none, the term is its own normal form.
     */
    @JvmStatic
    fun __reduce(atom: Atom): List<Atom> = JettaCallSite.reduceRuntimeRuleCall(JettaProgram.selfSpaceName, atom)

    /**
     * `letMatch <pattern> <value> <body>` — the runtime of MeTTa's pattern-`let`
     * (`(let (List $t) VALUE BODY)`), lowered by `LetRewriter`. [pattern] is the LHS
     * unreduced data (`(List $t)`), [value] the evaluated RHS (a result bag `List`, or a
     * single result), and [body] a lambda over the pattern's variables in document order.
     *
     * For each result, the pattern is unified against it ([TypeEngine.unify]); on success the
     * pattern variables' bindings are read back ([TypeEngine.resolve]) and passed positionally
     * to [body], whose results are spliced into the output bag. A result that fails to unify
     * contributes nothing (an empty branch, as in `match`). Multivalued (returns a `List`) so
     * it composes with `assertEqual`'s bag semantics.
     */
    @JvmStatic
    fun letMatch(pattern: Atom, value: Any?, body: JettaFunction): List<Atom> {
        val pat = pattern.bare()
        val vars = pat.variableNames().toList()

        val results: List<Any?> = when (val v = value.bare()) {
            is List<*> -> v
            null -> emptyList()
            else -> listOf(v)
        }
        val out = ArrayList<Atom>()
        for (raw in results) {
            val elem = raw.bare() as? Atom ?: continue
            val s = HashMap<String, Atom>()
            if (!TypeEngine.unify(pat, elem, s)) continue
            val args = Array<Any?>(vars.size) { i -> TypeEngine.resolve(Variable(vars[i]), s) }
            when (val res = body.apply(args)) {
                is List<*> -> res.forEach { it?.let { a -> out.add(a as Atom) } }
                is Atom -> out.add(res)
                null -> {}
                else -> out.add(Grounded(res))
            }
        }
        return out
    }

    /**
     * `unifyMatch <names> <a> <b> <then> <else>` — the runtime of minimal MeTTa's
     * `(unify $a $b $then $else)`, lowered by `FunctionRewriter`. [a] and [b] arrive as
     * unreduced data (meta-type `Atom`, as in hyperon) and are unified symmetrically —
     * either side may be the pattern. On success the bindings are passed positionally to
     * [thenBranch]; on failure the 0-arg [elseBranch] is applied. Branches are lambdas so
     * only the taken one is evaluated.
     *
     * [names] carries [thenBranch]'s parameter names as an `Expression` of `Symbol`s, in
     * parameter order. They cannot be collected from [a]/[b] (as [letMatch] does): an
     * in-scope variable is emitted as its value, which may itself contain variables. Symbols,
     * not Variables, so a name matching an enclosing slot is not replaced by its value.
     */
    @JvmStatic
    fun unifyMatch(
        names: Atom,
        a: Atom,
        b: Atom,
        thenBranch: JettaFunction,
        elseBranch: JettaFunction,
    ): List<Atom> {
        val left = a.bare()
        val right = b.bare()
        val s = HashMap<String, Atom>()
        if (!TypeEngine.unify(left, right, s)) return branchResult(elseBranch.apply(emptyArray()))
        val params = names.bare().let { n ->
            (n as? Expression)?.atoms?.mapNotNull { (it as? Symbol)?.name } ?: emptyList()
        }
        val args = Array<Any?>(params.size) { i -> TypeEngine.resolve(Variable(params[i]), s) }
        val results = branchResult(thenBranch.apply(args))
        // A binding of a variable that is not a branch parameter (carried in by a value, as in
        // `(let (a b) $x $x)` over `$x = ($a b)`) is applied to the result, as the reference
        // does: that answers `(a b)`, not `($a b)`.
        if (s.keys.all { it in params }) return results
        return results.map { if (it is Grounded<*>) it else TypeEngine.resolve(it.bare(), s) }
    }

    /**
     * `ifEqual <a> <b> <then> <else>` — the runtime of minimal MeTTa's
     * `(if-equal $a $b $then $else)`, lowered by `FunctionRewriter`. Like [unifyMatch] the
     * atoms arrive unreduced and only the taken branch lambda is evaluated.
     *
     * The comparison is structural equality, not unification, as in hyperon: a variable binds
     * nothing. Bound variables are substituted first.
     */
    @JvmStatic
    fun ifEqual(a: Atom, b: Atom, thenBranch: JettaFunction, elseBranch: JettaFunction): List<Atom> {
        val left = Matcher.resolveDeep(a.bare())
        val right = Matcher.resolveDeep(b.bare())
        val taken = if (left == right) thenBranch else elseBranch
        return branchResult(taken.apply(emptyArray()))
    }

    /** Normalise a branch lambda's result to the `List<Atom>` bag every JeTTa result is shaped as. */
    private fun branchResult(res: Any?): List<Atom> = when (res) {
        is List<*> -> res.mapNotNull { it as? Atom }
        is Atom -> listOf(res)
        null -> emptyList()
        else -> listOf(Grounded(res))
    }
}
