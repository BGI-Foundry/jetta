package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Rewrites a `(match SPACE PATTERN TEMPLATE)` by what its template needs: a template that calls a
 * function of this file ([isUserFunction]) or a builtin ([isReducibleName]) is evaluated per
 * binding, a nested `match` is lifted, and anything else is quoted as data.
 */
internal class MatchTemplateLowering(
    private val isUserFunction: (String) -> Boolean,
    private val isReducibleName: (String) -> Boolean,
    private val isMultivaluedFunction: (String) -> Boolean,
    private val rewriteAtom: (Atom) -> Atom,
) {
    fun rewriteMatchCall(match: Expression): Expression {
        val pattern = match.atoms[2]
        val template = match.atoms[3]
        val patternVars = pattern.variableNames()
        val calls = userCallsIn(template)

        // `(f $x)`: the match yields each binding of `$x`, and `f` is applied to it.
        if (isUserCall(template) && (template as Expression).atoms.size == 2 && template.atoms[1] is Variable) {
            val arg = Variable("__matchEvalArg")
            return flatMap(match, arg, Expression(template.atoms[0], arg), query(match, template.atoms[1]))
        }

        // A chained `match`, evaluated per outer result:
        //
        //   (match &self (:= (S K K x) $r)
        //     (match &self (:= $r $r2) $r2))
        //
        // The outer match yields each binding of the one variable the two share, which becomes
        // the parameter of the recursively rewritten inner match.
        if (template.headName() == "match") {
            val shared = patternVars.intersect(template.variableNames())
            if (shared.size == 1) {
                val v = Variable(shared.first())
                return flatMap(match, v, rewriteMatchCall(template as Expression), query(match, v))
            }
        }

        // One multivalued call inside a data tuple, depending on one match variable:
        //
        //   (match &self (Implication $a (Evaluation ($P $x))) (($P $x) proven by (explain $a)))
        //   =>  flat-map? (\ $a. map? (\ $r. (($P $x) proven by $r)) (explain $a))
        //                 (match &self <pattern> (quote $a))
        //
        // so the outer match drives `$a` and each result `$r` is spliced back into the tuple.
        val call = calls.singleOrNull()
        val callName = call.headName()
        val callVars = call?.variableNames()?.intersect(patternVars).orEmpty()
        if (callName != null && callVars.size == 1 && isMultivaluedFunction(callName)) {
            val drive = Variable(callVars.first())
            val result = Variable("__matchEvalRes")
            val spliced = Lambda(listOf(result), null, replaceSubExpression(template, call!!, result), position = match.position)
            return flatMap(match, drive, Expression(Special(Predefined.MAP_), spliced, call), query(match, drive))
        }

        // User calls over the match's own pattern variables:
        //
        //   (match &self (.tv (Implication $y $x) (stv $s $c))
        //     (stv (* $s (s-tv (TV $y))) (* $c (c-tv (TV $y)))))
        //
        // A compiled template lambda would capture those variables when it is created, before
        // the match binds them, so the runtime substitutes first and then reduces applicatively.
        if (calls.any { c -> c.variableNames().any { it in patternVars } }) {
            return query(match, template, head = Symbol("matchReduceTemplate"))
        }

        // Any other reducible call, e.g. `((add-atom …) (remove-atom …))`: evaluated once per
        // binding. The lambda parameter is a throwaway; the pattern variables reach the template
        // through the binding stack, which each result's BoundAtom snapshot installs. `map?`, not
        // `flat-map?`: the lambda yields ONE value per binding.
        if (template.anyInExpressions(::isReducibleCall)) {
            val throwaway = Variable("__matchTmpl")
            val lambda = Lambda(listOf(throwaway), null, rewriteAtom(template), position = match.position)
            return Expression(Special(Predefined.MAP_), lambda, query(match, throwaway))
        }

        // A grounded-operator template, `(match &kb (, …) (- $y $x))`: hyperon evaluates the
        // substituted `(- 1.5 0.7)` to 0.8.
        if (template is Expression && template.atoms.size == 3 && template.atoms[0].operatorName() in GROUNDED_OPS) {
            return query(match, template, head = Symbol("matchReduce"))
        }

        // A rule-body query, `(match &m (= (f 2) $x) $x)`: hyperon evaluates the body it binds.
        // Only this shape; a `match` over data facts returns its bindings verbatim.
        if (isRuleBodyQuery(pattern, template)) {
            return query(match, template, head = Symbol("matchReduceDeep"))
        }

        return query(match, template)
    }

    /** `(HEAD SPACE (quote PATTERN) (quote DST))` over [match]'s space and pattern. */
    private fun query(match: Expression, dst: Atom, head: Atom = match.atoms[0]): Expression =
        match.copy(listOf(head, match.atoms[1], quoteAtom(match.atoms[2]), quoteAtom(dst)))

    /** `flat-map? (\ PARAM. BODY) SOURCE`. */
    private fun flatMap(match: Expression, param: Variable, body: Atom, source: Atom): Expression =
        Expression(Special(Predefined.FLAT_MAP_), Lambda(listOf(param), null, body, position = match.position), source)

    private fun isUserCall(atom: Atom): Boolean = atom.headName()?.let(isUserFunction) == true

    /** A call to a function of this file or to a builtin; a nested `match` has its own route. */
    private fun isReducibleCall(atom: Atom): Boolean =
        atom.headName()?.let { it != "match" && (isUserFunction(it) || isReducibleName(it)) } == true

    /** Every call to a function of this file inside [atom], outermost first. */
    private fun userCallsIn(atom: Atom): List<Expression> {
        val result = mutableListOf<Expression>()
        fun walk(a: Atom) {
            if (a !is Expression) return
            if (isUserCall(a)) result += a
            a.atoms.forEach(::walk)
        }
        walk(atom)
        return result
    }

    /** Pattern `(= <lhs> $x)` with template `$x`: the match answers a rule body. */
    private fun isRuleBodyQuery(pattern: Atom, template: Atom): Boolean =
        template is Variable && pattern is Expression && pattern.atoms.size == 3 &&
            pattern.atoms[0].operatorName() == Predefined.PATTERN &&
            (pattern.atoms[2] as? Variable)?.name == template.name

    /** Every occurrence of [target] in [atom] replaced by [replacement] (structural equality). */
    private fun replaceSubExpression(atom: Atom, target: Expression, replacement: Atom): Atom = when {
        atom == target -> replacement
        atom is Expression -> atom.copy(atom.atoms.map { replaceSubExpression(it, target, replacement) })
        else -> atom
    }

    private companion object {
        /** Grounded binary operators a match template may apply, in either spelling. */
        val GROUNDED_OPS = setOf("+", "-", "*", "/", "div", "%", "mod", "<", ">", "<=", ">=", "==")
    }
}

internal fun quoteAtom(atom: Atom): Atom = Expression(PredefinedAtoms.QUOTE, atom)
