package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Lowers minimal MeTTa's pattern-binding branches — `unify`, `if-equal`, `case` and the pattern
 * `let`, which the reference defines through `unify` — onto the `unifyMatch` / `ifEqual` runtime
 * helpers, threading the set of variables bound around each form.
 */
internal class UnifyLowering(
    private val metaUses: MetaUseWalker,
    private val isReducibleName: (String) -> Boolean,
) {
    /**
     * Lower minimal MeTTa's `(unify $a $b $then $else)` onto the runtime `JettaProgram.unifyMatch`
     * helper — `(unifyMatch (names…) $a $b (\ (names…) $then) (\ () $else))`.
     *
     * The two atoms are unified symmetrically (the pattern may be on either side), and only the
     * taken branch is evaluated, hence two lambdas.
     *
     * The then-branch's parameters are exactly the variables the unification binds that are NOT
     * already in [scope]: an in-scope name must stay a capture of the enclosing slot, and as a
     * parameter it would be shadowed by an unbound `Variable`. Scope is threaded top-down because
     * a `unify`'s pattern variables are binders for its then-branch but ordinary values for a
     * `unify` nested in that branch.
     *
     * Divergence: the then-branch is a compiled lambda, evaluated with the bindings but not
     * substituted into. Visible only when the branch is a runtime-built template sharing variable
     * names with the unified pair.
     */
    private fun lowerUnify(expression: Expression, scope: Set<String>, alsoBound: List<String> = emptyList()): Atom {
        val a = expression.atoms[1]
        val b = expression.atoms[2]
        val thenBranch = expression.atoms[3]
        val elseBranch = expression.atoms[4]
        // [alsoBound]: variables the unification binds although neither side NAMES them here —
        // the free variables of a pattern-`let`'s value, which reaches `unify` as `$__letValue`.
        val bound = (a.variableNames() + b.variableNames() + alsoBound).distinct().filter { it !in scope }
        val inner = scope + bound
        val params = Expression(bound.map { Variable(it) }, position = expression.position)
        return Expression(
            listOf(
                Symbol(UNIFY_MATCH_KEYWORD, position = expression.position),
                // The parameter NAMES, as Symbols: the runtime helper needs them to pass the
                // bindings positionally, and a quoted Symbol never collapses to a slot the way a
                // quoted Variable would. See JettaProgram.unifyMatch.
                Expression(bound.map { Symbol(it) }, position = expression.position),
                lowerUnifyForms(a, scope),
                lowerUnifyForms(b, scope),
                Expression(
                    listOf(Special(Predefined.LAMBDA), params, lowerUnifyForms(thenBranch, inner)),
                    position = thenBranch.position,
                ),
                Expression(
                    listOf(
                        Special(Predefined.LAMBDA),
                        Expression(emptyList(), position = elseBranch.position),
                        lowerUnifyForms(elseBranch, scope),
                    ),
                    position = elseBranch.position,
                ),
            ),
            position = expression.position,
        )
    }

    /**
     * Lower `(if-equal $a $b $then $else)` onto the runtime `ifEqual` helper. [lowerUnify]'s
     * sibling: the same two-branch shape, but an equality binds nothing, so both branches are
     * parameterless and no scope analysis is needed — only the recursion into them.
     */
    private fun lowerIfEqual(expression: Expression, scope: Set<String>): Atom {
        fun branch(atom: Atom): Atom = Expression(
            listOf(
                Special(Predefined.LAMBDA),
                Expression(emptyList(), position = atom.position),
                lowerUnifyForms(atom, scope),
            ),
            position = atom.position,
        )
        return Expression(
            listOf(
                Symbol(IF_EQUAL_MATCH_KEYWORD, position = expression.position),
                lowerUnifyForms(expression.atoms[1], scope),
                lowerUnifyForms(expression.atoms[2], scope),
                branch(expression.atoms[3]),
                branch(expression.atoms[4]),
            ),
            position = expression.position,
        )
    }

    /**
     * `(case VAL ((PAT BODY) …))` as the reference defines it: every result of VAL is matched
     * against the patterns by UNIFICATION, the first clause that unifies wins, and a result no
     * clause unifies with yields nothing. An `Empty` clause fires when VAL has no result at all.
     *
     *     (let $__case VAL (unify $__case PAT1 BODY1 (unify $__case PAT2 BODY2 (empty))))
     *
     * and, with an `(Empty E)` clause, VAL's results are collected first so that their absence
     * can be seen:
     *
     *     (let $__bag (collapse VAL) (unify $__bag () E (let $__case (superpose $__bag) …)))
     *
     * Returns null for a malformed clause list.
     */
    private fun desugarCase(expression: Expression): Atom? {
        val clausesExpr = expression.atoms[2] as? Expression ?: return null
        val clauses = clausesExpr.atoms.map { it as? Expression ?: return null }
        if (clauses.any { it.atoms.size != 2 }) return null
        val position = expression.position
        fun sym(name: String) = Symbol(name, position = position)
        fun expr(vararg atoms: Atom) = Expression(atoms.toList(), position = position)
        val caseVar = Variable(CASE_VARIABLE, position = position)
        val isEmptyClause = { c: Expression -> (c.atoms[0] as? Symbol)?.name == "Empty" }
        var chain: Atom = expr(sym("empty"))
        for (clause in clauses.filterNot(isEmptyClause).asReversed()) {
            chain = expr(sym(UNIFY_KEYWORD), caseVar, clause.atoms[0], clause.atoms[1], chain)
        }
        val emptyClause = clauses.firstOrNull(isEmptyClause)
            ?: return expr(sym(LetRewriter.LET_KEYWORD), caseVar, expression.atoms[1], chain)
        val bag = Variable(CASE_BAG_VARIABLE, position = position)
        // The emptiness test is a `unify` against `()` rather than an `if`: its branches are
        // lambdas, so the `superpose` over the bag is lifted INSIDE the else-branch. Under an `if`
        // the lift hoists it above the test, and an empty bag then maps over nothing at all.
        return expr(
            sym(LetRewriter.LET_KEYWORD), bag, expr(sym("collapse"), expression.atoms[1]),
            expr(
                sym(UNIFY_KEYWORD), bag, Expression(emptyList(), position = position),
                emptyClause.atoms[1],
                expr(sym(LetRewriter.LET_KEYWORD), caseVar, expr(sym("superpose"), bag), chain),
            ),
        )
    }

    /**
     * A `match` whose template BRANCHES — holds an `if`, a `unify` or a `case` — evaluated the way
     * the reference evaluates it: once per match, with the pattern's variables bound to that
     * match's values.
     *
     *     (match S P T)  →  (let ($v1 … $vn) (match S P ($v1 … $vn)) T)
     *
     * The match answers the tuple of its variables' values, and the pattern-`let` makes those
     * variables parameters of the lambda holding T. The template paths of
     * `FunctionRewriter.rewriteMatchCall` cannot serve a branching form: a template compiled as a
     * lambda captures the pattern variables before the match has run.
     *
     * Only variables not already in [scope] become parameters: one bound around the `match` is a
     * value the pattern is matched against, and stays a capture of the enclosing slot.
     */
    private fun evaluateTemplateOverBindings(expression: Expression, scope: Set<String>): Atom {
        val position = expression.position
        val names = expression.atoms[2].variableNames().filter { it !in scope }
        fun tuple() = Expression(names.map { Variable(it, position = position) }, position = position)
        return Expression(
            listOf(
                Symbol(LetRewriter.LET_KEYWORD, position = position),
                tuple(),
                expression.copy(atoms = listOf(expression.atoms[0], expression.atoms[1], expression.atoms[2], tuple())),
                expression.atoms[3],
            ),
            position = position,
        )
    }

    /** Whether [atom] holds a form whose branch depends on a VALUE: `if`, `unify`, `case`. */
    private fun containsBranchingForm(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.isEmpty()) return false
        val head = atom.atoms[0]
        if (head.isAnyQuoteHead()) return false
        // The parser already makes `if` a `Special`; `unify`/`case` are still Symbols here.
        val name = (head as? Symbol)?.name ?: (head as? Special)?.value
        if ((name == Predefined.IF && atom.atoms.size == 4) ||
            (name == UNIFY_KEYWORD && atom.atoms.size == 5) ||
            (name == CASE_KEYWORD && atom.atoms.size == 3)
        ) return true
        return atom.atoms.any { containsBranchingForm(it) }
    }

    /**
     * A `let` left-hand side that is a STRUCTURE to unify, not a variable to bind: any expression
     * but the `(quote $v)` form, which `LetRewriter` lowers onto its quote peeler.
     */
    private fun isStructuralPattern(lhs: Atom): Boolean {
        if (lhs !is Expression) return false
        val head = lhs.atoms.firstOrNull()
        return !(head.isAnyQuoteHead() && lhs.atoms.size == 2 && lhs.atoms[1] is Variable)
    }

    /**
     * Rewrite every `unify` form in [atom] with [scope] carrying the variable names bound around
     * it. Binder forms (`let`, `let*`, `chain`, a lambda, and `unify`'s own then-branch) extend
     * the scope for their body only; `quote`d data is left untouched.
     */
    fun lowerUnifyForms(atom: Atom, scope: Set<String>): Atom {
        if (atom !is Expression || atom.atoms.isEmpty()) return atom
        val head = atom.atoms[0]
        val name = (head as? Symbol)?.name
        if (head.isAnyQuoteHead()) return atom
        if (name == UNIFY_KEYWORD && atom.atoms.size == 5) return lowerUnify(atom, scope)
        if (name == CASE_KEYWORD && atom.atoms.size == 3) {
            desugarCase(atom)?.let { return lowerUnifyForms(it, scope) }
        }
        if (name == IF_EQUAL_KEYWORD && atom.atoms.size == 5) return lowerIfEqual(atom, scope)
        if (name == LetRewriter.LET_KEYWORD && atom.atoms.size == 4 && isStructuralPattern(atom.atoms[1])) {
            // A pattern-`let` is a `unify`, as the reference defines it:
            // `(= (let $p $a $t) (unify $a $p $t Empty))`. So it binds the variables of both
            // sides — `(let ($a $b 3) (1 2 $c) …)` gives `$c` = 3. A failed match yields nothing.
            // The value is evaluated first through a variable `let`, as the reference's `let`
            // reduces it before handing it to `unify`.
            val position = atom.position
            val value = Variable(LET_VALUE_VARIABLE, position = position)
            // A variable free in the value is bound by the unification to the pattern's subterm,
            // which may be a computation (`$z` bound to an `if`); the reference evaluates it after
            // substitution, so it is forced where its value is used.
            val valueFree = atom.atoms[2].variableNames().distinct().filter { it !in scope && it != LET_VALUE_VARIABLE }
            val body = if (valueFree.isEmpty() || !isReducibleName(Predefined.FORCE)) atom.atoms[3]
            else metaUses.walkMetaUses(atom.atoms[3], true, false, emptyMap()) { v, isTerm ->
                if (!isTerm && v.name in valueFree) Expression(Symbol(Predefined.FORCE), v) else v
            }
            val unify = Expression(
                listOf(
                    Symbol(UNIFY_KEYWORD, position = position), value, atom.atoms[1], body,
                    Expression(listOf(Symbol("empty", position = position)), position = position),
                ),
                position = position,
            )
            return Expression(
                listOf(
                    Symbol(LetRewriter.LET_KEYWORD, position = position), value,
                    lowerUnifyForms(atom.atoms[2], scope),
                    lowerUnify(unify, scope + LET_VALUE_VARIABLE, valueFree),
                ),
                position = position,
            )
        }
        if (name == LetRewriter.LET_KEYWORD && atom.atoms.size == 4) {
            return atom.copy(
                atoms = listOf(
                    head,
                    atom.atoms[1],
                    lowerUnifyForms(atom.atoms[2], scope),
                    lowerUnifyForms(atom.atoms[3], scope + atom.atoms[1].variableNames()),
                )
            )
        }
        // `(match SPACE PATTERN TEMPLATE)` binds PATTERN's variables in TEMPLATE: a `unify` (or a
        // `case`) in the template must see them as values, not as fresh binders of its own.
        if (name == MATCH_KEYWORD && atom.atoms.size == 4) {
            if (containsBranchingForm(atom.atoms[3])) {
                return lowerUnifyForms(evaluateTemplateOverBindings(atom, scope), scope)
            }
            return atom.copy(
                atoms = listOf(
                    head,
                    lowerUnifyForms(atom.atoms[1], scope),
                    atom.atoms[2],
                    lowerUnifyForms(atom.atoms[3], scope + atom.atoms[2].variableNames()),
                )
            )
        }
        // `(chain X $v T)` binds `$v` in T only. Handled here as written, before the rewrite onto
        // `let` further down, so a `unify` in either position sees the right scope.
        if (name == FunctionRewriter.CHAIN_KEYWORD && atom.atoms.size == 4) {
            return atom.copy(
                atoms = listOf(
                    head,
                    lowerUnifyForms(atom.atoms[1], scope),
                    atom.atoms[2],
                    lowerUnifyForms(atom.atoms[3], scope + atom.atoms[2].variableNames()),
                )
            )
        }
        if (name == LetRewriter.LETSTAR_KEYWORD && atom.atoms.size == 3) {
            val bindings = atom.atoms[1] as? Expression ?: return atom
            // `let*` is nested `let`s, desugared here so each pair takes the `let` branch above
            // with the scope its predecessors built (a structural pair lowers through `unify`).
            if (bindings.atoms.any { it !is Expression || it.atoms.size != 2 }) return atom
            val nested = bindings.atoms.foldRight(atom.atoms[2]) { pair, body ->
                pair as Expression
                Expression(
                    listOf(Symbol(LetRewriter.LET_KEYWORD, position = atom.position), pair.atoms[0], pair.atoms[1], body),
                    position = atom.position,
                )
            }
            return lowerUnifyForms(nested, scope)
        }
        if (head is Special && head.value == Predefined.LAMBDA && atom.atoms.size == 3) {
            return atom.copy(
                atoms = listOf(
                    head,
                    atom.atoms[1],
                    lowerUnifyForms(atom.atoms[2], scope + atom.atoms[1].variableNames()),
                )
            )
        }
        return atom.copy(atoms = atom.atoms.map { lowerUnifyForms(it, scope) })
    }

    private companion object {
        /**
         * minimal MeTTa's unification branch, lowered onto the `unifyMatch` runtime helper by
         * [lowerUnify] — the one primitive here that is NOT rewritten away, because a failed match
         * has to reach an else-branch.
         */
        const val UNIFY_KEYWORD = "unify"
        const val CASE_KEYWORD = "case"
        const val MATCH_KEYWORD = "match"
        const val LET_VALUE_VARIABLE = "__letValue"
        const val CASE_VARIABLE = "__case"
        const val CASE_BAG_VARIABLE = "__caseBag"
        const val UNIFY_MATCH_KEYWORD = "unifyMatch"

        /**
         * minimal MeTTa's structural-comparison branch. Same lowering as [UNIFY_KEYWORD] minus the
         * bindings — nothing is bound by an equality — so both branches take no parameters.
         */
        const val IF_EQUAL_KEYWORD = "if-equal"
        const val IF_EQUAL_MATCH_KEYWORD = "ifEqual"
    }
}
