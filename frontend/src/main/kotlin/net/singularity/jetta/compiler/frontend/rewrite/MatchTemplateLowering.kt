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
    /**
     * Check if an atom is a call to a known defined function (top-level).
     */
    private fun isFunctionCall(atom: Atom): Boolean {
        if (atom !is Expression) return false
        // The empty expression `()` is ordinary data — MeTTa's nil-like value, and a routine
        // operand (`(== $list ())`). It has no head to look up.
        val head = atom.atoms.firstOrNull() ?: return false
        return head is Symbol && isUserFunction(head.name)
    }

    fun rewriteMatchCall(expression: Expression): Expression {
        val template = expression.atoms[3]

        if (isFunctionCall(template)) {
            val templateExpr = template as Expression
            val funcSymbol = templateExpr.atoms[0]
            val funcArgs = templateExpr.atoms.drop(1)

            if (funcArgs.size == 1 && funcArgs[0] is Variable) {
                val lambdaVar = Variable("__matchEvalArg")
                val matchCall = Expression(
                    expression.atoms[0],
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(funcArgs[0])
                )
                val lambdaBody = Expression(funcSymbol, lambdaVar)
                val lambda = Lambda(
                    listOf(lambdaVar),
                    null,
                    lambdaBody,
                    position = expression.position
                )
                return Expression(Special(Predefined.FLAT_MAP_), lambda, matchCall)
            }
        }

        // Chained `match` — the template is itself a `match`, evaluated per outer result:
        //
        //   (match &self (:= (S K K x) $r)
        //     (match &self (:= $r $r2) $r2))
        //
        // Rewritten as a flat-map: the outer match yields each binding of the shared variable
        // (`$r`), which becomes the lambda parameter of the recursively-rewritten inner match.
        // Only exactly one shared variable is handled.
        if (isMatchCall(template)) {
            val innerMatch = template as Expression
            val outerPattern = expression.atoms[2]
            val shared = outerPattern.variableNames()
                .intersect(innerMatch.variableNames())

            if (shared.size == 1) {
                val sharedVar = Variable(shared.first())
                val outerCall = Expression(
                    expression.atoms[0],         // match
                    expression.atoms[1],         // &self
                    quoteAtom(outerPattern),
                    quoteAtom(sharedVar)         // dst yields the shared var's binding per match
                )
                // Recurse so chained-of-chained matches collapse correctly.
                val innerRewritten = rewriteMatchCall(innerMatch)
                val lambda = Lambda(
                    listOf(sharedVar),
                    null,
                    innerRewritten,
                    position = expression.position
                )
                return Expression(Special(Predefined.FLAT_MAP_), lambda, outerCall)
            }
        }

        // A template with one nested call inside a data tuple:
        //   (match &self (Implication $a (Evaluation ($P $x))) (($P $x) proven by (explain $a)))
        // The call is lifted:
        //   flat-map? (\ $a. map? (\ $r. (($P $x) proven by $r))  (explain $a))
        //             (match &self <pattern> (quote $a))
        // so the outer match drives `$a` and each result `$r` is spliced back into the tuple.
        // Only one nested call, depending on exactly one match-bound variable.
        if (template is Expression) {
            val nestedCalls = collectNestedFunctionCalls(template)
            if (nestedCalls.size == 1) {
                val call = nestedCalls[0]
                val callName = (call.atoms[0] as? Symbol)?.name
                val matchVars = expression.atoms[2].variableNames()
                val callVars = call.variableNames().intersect(matchVars)
                // Only a multivalued call is lifted: map?/flat-map? need it to return a List.
                if (callName != null && callVars.size == 1 && isMultivaluedFunction(callName)) {
                    val driveVar = Variable(callVars.first())
                    val resultVar = Variable("__matchEvalRes")
                    val splicedTemplate = replaceSubExpression(template, call, resultVar)
                    val matchCall = Expression(
                        expression.atoms[0],
                        expression.atoms[1],
                        quoteAtom(expression.atoms[2]),
                        quoteAtom(driveVar)
                    )
                    val innerLambda = Lambda(
                        listOf(resultVar),
                        null,
                        splicedTemplate,
                        position = expression.position
                    )
                    val inner = Expression(Special(Predefined.MAP_), innerLambda, call)
                    val outerLambda = Lambda(
                        listOf(driveVar),
                        null,
                        inner,
                        position = expression.position
                    )
                    return Expression(Special(Predefined.FLAT_MAP_), outerLambda, matchCall)
                }
            }
        }

        // A template whose user-function calls are over the match's own pattern variables:
        //
        //   (match &self (.tv (Implication $y $x) (stv $s $c))
        //     (stv (* $s (s-tv (TV $y))) (* $c (c-tv (TV $y)))))
        //
        // The lambda path below cannot serve it: a pattern variable is captured into the lambda
        // when it is created, before the match has run. `matchReduceTemplate` substitutes first
        // and then reduces applicatively; data parts stay as written. Only user calls count
        // (`isFunctionCall` reads the file's functions); system-call templates keep the lambda path.
        if (template is Expression) {
            val nestedCalls = collectNestedFunctionCalls(template)
            val matchVars = expression.atoms[2].variableNames()
            val dependsOnMatchVars = nestedCalls.any { call ->
                call.variableNames().any { it in matchVars }
            }
            if (dependsOnMatchVars) {
                return expression.copy(
                    listOf(
                        Symbol("matchReduceTemplate"),
                        expression.atoms[1],
                        quoteAtom(expression.atoms[2]),
                        quoteAtom(template)
                    )
                )
            }
        }

        // General case: the template contains a reducible call (builtin, user or imported),
        // e.g. `((add-atom …) (remove-atom …))`. It is evaluated once per match binding: the
        // match's BoundAtom snapshot installs the pattern-variable bindings, and the template
        // reduces with its free variables resolved from them. The lambda parameter is a
        // throwaway: the pattern variables flow through the binding stack.
        if (templateHasReducibleCall(template)) {
            val throwaway = Variable("__matchTmpl")
            val matchCall = expression.copy(
                listOf(
                    expression.atoms[0],
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(throwaway)
                )
            )
            val lambda = Lambda(
                listOf(throwaway),
                null,
                rewriteAtom(template),
                position = expression.position
            )
            // map?, not flat-map?: the lambda yields ONE value per binding, not a List.
            return Expression(Special(Predefined.MAP_), lambda, matchCall)
        }

        // Grounded-operator template, e.g. `(match &kb (, …) (- $y $x))`: hyperon evaluates the
        // substituted `(- 1.5 0.7)` to 0.8. `matchReduce` runs each substituted result through
        // the runtime grounded-op reducer.
        if (templateIsGroundedOp(template)) {
            return expression.copy(
                listOf(
                    Symbol("matchReduce"),
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(template)
                )
            )
        }

        // A rule-body query — `(match &m (= (f 2) $x) $x)`, the template being the pattern's body
        // variable. hyperon evaluates the rule body it binds, so `matchReduceDeep` runs each
        // result through the full evaluator. Only this shape: a `match` over data facts keeps
        // returning its bindings verbatim.
        if (templateIsRuleBodyVariable(expression.atoms[2], template)) {
            return expression.copy(
                listOf(
                    Symbol("matchReduceDeep"),
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(template)
                )
            )
        }

        return expression.copy(
            listOf(
                expression.atoms[0],
                expression.atoms[1],
                quoteAtom(expression.atoms[2]),
                quoteAtom(expression.atoms[3])
            )
        )
    }

    /** Grounded binary operators whose surface/Predefined spellings a match template may use. */
    private val groundedOpNames = setOf(
        "+", "-", "*", "/", "div", "%", "mod", "<", ">", "<=", ">=", "==",
    )

    /**
     * Is this a rule-BODY query — pattern `(= <lhs> $x)` whose template is that same `$x`? Then
     * the match answers with a rule body, which the enclosing form evaluates in hyperon. Both
     * spellings of the `=` head are accepted (a [Special] after canonicalisation, a [Symbol] as
     * written).
     */
    private fun templateIsRuleBodyVariable(pattern: Atom, template: Atom): Boolean {
        if (template !is Variable) return false
        if (pattern !is Expression || pattern.atoms.size != 3) return false
        val head = when (val h = pattern.atoms[0]) {
            is Special -> h.value
            is Symbol -> h.name
            else -> return false
        }
        if (head != Predefined.PATTERN) return false
        return (pattern.atoms[2] as? Variable)?.name == template.name
    }

    /**
     * Is [atom] a grounded-operator application `(op a b)` — head a Special (`+`/`-`/…) or a
     * grounded-op Symbol (`div`/`mod`)? Such a match template is evaluated after binding
     * substitution (routed to `matchReduce`). Special-headed arithmetic is invisible to
     * [templateHasReducibleCall], which only sees Symbol heads.
     */
    private fun templateIsGroundedOp(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.size != 3) return false
        val op = when (val h = atom.atoms[0]) {
            is Special -> h.value
            is Symbol -> h.name
            else -> return false
        }
        return op in groundedOpNames
    }

    /**
     * Does [atom] contain, anywhere, a reducible call — an Expression whose head Symbol is a
     * user function ([isUserFunction]) or a system/imported function ([isReducibleName])? A nested
     * `match` is excluded (the chained-match path handles it); Special-headed forms
     * (arithmetic/if/…) are naturally excluded since their head is not a Symbol. Drives
     * [rewriteMatchCall]'s decision to reduce the template per binding rather than quote it.
     */
    private fun templateHasReducibleCall(atom: Atom): Boolean = when (atom) {
        is Expression -> {
            val headName = (atom.atoms.firstOrNull() as? Symbol)?.name
            val headIsReducible = headName != null && headName != "match" &&
                (isUserFunction(headName) || isReducibleName(headName))
            headIsReducible || atom.atoms.any { templateHasReducibleCall(it) }
        }

        else -> false
    }

    /**
     * Collect function-call sub-expressions (head is a Symbol naming a known defined
     * function) anywhere inside [atom]. Used by [rewriteMatchCall] to detect calls
     * nested inside a compound match template.
     */
    private fun collectNestedFunctionCalls(atom: Atom): List<Expression> {
        val result = mutableListOf<Expression>()
        fun walk(a: Atom) {
            if (a is Expression) {
                if (isFunctionCall(a)) result.add(a)
                a.atoms.forEach(::walk)
            }
        }
        walk(atom)
        return result
    }

    /**
     * Structurally replace every occurrence of [target] inside [atom] with [replacement].
     * Used by [rewriteMatchCall] to splice a nested call's fresh result variable back into
     * the surrounding template. ([Expression.equals] is structural.)
     */
    private fun replaceSubExpression(atom: Atom, target: Expression, replacement: Atom): Atom =
        when {
            atom == target -> replacement
            atom is Expression -> atom.copy(atom.atoms.map { replaceSubExpression(it, target, replacement) })
            else -> atom
        }

    private fun isMatchCall(atom: Atom): Boolean {
        if (atom !is Expression) return false
        val head = atom.atoms.firstOrNull() ?: return false
        return head is Symbol && head.name == "match"
    }
}

internal fun quoteAtom(atom: Atom): Atom = Expression(PredefinedAtoms.QUOTE, atom)
