package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Desugars MeTTa's `let` / `let*` binding forms.
 *
 * Form 1 (variable LHS) becomes a lambda application:
 *  `(let $var $value $body)`  →  `((\ ($var) $body) $value)`
 *
 * Form 2 (pattern LHS, e.g. `(let (List $t) (get-type ...) $t)`) is lowered onto the
 * runtime `letMatch` helper, which unifies the pattern against each result and applies a
 * lambda over the pattern's variables.
 *
 * Runs after [FunctionRewriter] and before [LambdaRewriter] so the synthesised
 * `(\ …)` form is then converted to a [Lambda] IR node.
 */
class LetRewriter : Rewriter {
    override fun rewrite(source: ParsedSource): ParsedSource {
        val result = source.code.map { atom ->
            if (atom is FunctionDefinition) {
                atom.copy(body = rewriteAtom(atom.body))
            } else atom
        }
        return ParsedSource(source.filename, result)
    }

    private fun rewriteAtom(atom: Atom): Atom = when (atom) {
        is Expression -> rewriteExpression(atom)
        is Match -> Match(
            branches = atom.branches.map { branch ->
                MatchBranch(
                    cond = branch.cond?.let { rewriteAtom(it) as Expression },
                    body = rewriteAtom(branch.body),
                    destructuredBindings = branch.destructuredBindings,
                    sourceOrdinal = branch.sourceOrdinal,
                )
            },
            returnType = atom.returnType,
            position = atom.position,
        )
        else -> atom
    }

    private fun rewriteExpression(expression: Expression): Atom {
        if (expression.atoms.isEmpty()) return expression

        val head = expression.atoms[0]
        // quoted data is left as written — a `let` in it is a term, not a binding
        if (expression.atoms.size == 2 && head == PredefinedAtoms.QUOTE) return expression
        // `(let* (($v1 e1) ($v2 e2) …) body)` desugars to right-nested `let`s,
        // `(let $v1 e1 (let $v2 e2 … body))`, so each binding sees the earlier ones.
        if (head is Symbol && head.name == LETSTAR_KEYWORD && expression.atoms.size == 3) {
            val bindings = expression.atoms[1]
            if (bindings is Expression) {
                var acc = expression.atoms[2]
                for (pair in bindings.atoms.reversed()) {
                    if (pair is Expression && pair.atoms.size == 2) {
                        acc = Expression(
                            listOf(Symbol(LET_KEYWORD), pair.atoms[0], pair.atoms[1], acc),
                            position = expression.position,
                        )
                    }
                }
                return rewriteAtom(acc)
            }
        }
        if (head is Symbol && head.name == LET_KEYWORD && expression.atoms.size == 4) {
            val lhs = sourceQuotePattern(expression.atoms[1])
            val rawValue = expression.atoms[2]
            val rawBody = expression.atoms[3]
            if (lhs is Variable) {
                val value = rewriteAtom(rawValue)
                val body = rewriteAtom(rawBody)
                val paramList = Expression(listOf(lhs), position = lhs.position)
                val lambdaForm = Expression(
                    listOf(Special(Predefined.LAMBDA), paramList, body),
                    position = expression.position,
                )
                return Expression(
                    listOf(lambdaForm, value),
                    position = expression.position,
                )
            }
            // `(let (quote $v) VAL BODY)` binds `$v` to the content of VAL's quote
            // (VAL = `(quote X)` ⇒ `$v = X`). Lowered to Form 1 over the runtime `__unquote`
            // helper: `(let $v (__unquote VAL) BODY)`.
            if (lhs is Expression && lhs.atoms.size == 2 && isQuoteHead(lhs.atoms[0]) &&
                lhs.atoms[1] is Variable
            ) {
                val v = lhs.atoms[1] as Variable
                val unquoted = Expression(
                    listOf(Symbol(UNQUOTE_KEYWORD), rawValue),
                    position = rawValue.position,
                )
                return rewriteAtom(
                    Expression(
                        listOf(Symbol(LET_KEYWORD), v, unquoted, rawBody),
                        position = expression.position,
                    )
                )
            }
            // A structural pattern LHS, e.g. `(let (List $t) VAL BODY)`, lowers to
            // `(letMatch (List $t) VAL (\ ($t) BODY))`: `letMatch` unifies the pattern with each
            // result of VAL and applies the lambda to the bindings, positionally in the document
            // order [collectPatternVars] produces. Any number of pattern variables is allowed.
            //
            // Divergence: only the pattern's variables are bound. A value-side variable that
            // unification also binds — `$c` in `(let ($a $b 3) (1 2 $c) ($a $b $c))` — stays free
            // in BODY; closing it would need the parameter names passed as data, as `unify` does.
            if (lhs is Expression) {
                val vars = collectPatternVars(lhs)
                // A ground pattern lowers too: `(let (a b) $x $x)` runs the body (a lambda of no
                // parameters) once per result of VAL that unifies with `(a b)`.
                run {
                    val value = rewriteAtom(rawValue)
                    val body = rewriteAtom(rawBody)
                    val paramList = Expression(vars.map { Variable(it) }, position = lhs.position)
                    val lambda = Expression(
                        listOf(Special(Predefined.LAMBDA), paramList, body),
                        position = expression.position,
                    )
                    return Expression(
                        listOf(Symbol(LETMATCH_KEYWORD), lhs, value, lambda),
                        position = expression.position,
                    )
                }
            }
            // Any other LHS falls through to the generic rewrite.
        }

        return Expression(
            expression.atoms.map { rewriteAtom(it) },
            position = expression.position,
        )
    }

    /**
     * A source `(quote X)` reaches here as the compiler's quote of the whole term (see
     * `FunctionRewriter.rewriteExpression`: the wrapper is kept as data). In a PATTERN it is the
     * term `(quote X)` itself — peel the compiler's layer so it is matched as written.
     */
    private fun sourceQuotePattern(lhs: Atom): Atom {
        if (lhs !is Expression || lhs.atoms.size != 2 || lhs.atoms[0] != PredefinedAtoms.QUOTE) return lhs
        val inner = lhs.atoms[1]
        return if (inner is Expression && (inner.atoms.firstOrNull() as? Symbol)?.name == "quote") inner else lhs
    }

    private fun isQuoteHead(head: Atom): Boolean =
        (head as? Symbol)?.name == "quote" || (head as? Special)?.value == "quote"

    /** Variable names occurring in [pattern], in document order, deduplicated. */
    private fun collectPatternVars(pattern: Atom): List<String> {
        val out = LinkedHashSet<String>()
        fun go(a: Atom) {
            when (a) {
                is Variable -> out.add(a.name)
                is Expression -> a.atoms.forEach(::go)
                else -> {}
            }
        }
        go(pattern)
        return out.toList()
    }

    companion object {
        const val LET_KEYWORD = "let"
        const val LETSTAR_KEYWORD = "let*"
        const val UNQUOTE_KEYWORD = "__unquote"
        const val LETMATCH_KEYWORD = "letMatch"
    }
}
