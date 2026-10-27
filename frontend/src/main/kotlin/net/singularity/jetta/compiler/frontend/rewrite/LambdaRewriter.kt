package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.rewrite.messages.ExpectVariableButFoundMessage

class LambdaRewriter(private val messageCollector: MessageCollector) : Rewriter {
    override fun rewrite(source: ParsedSource): ParsedSource {
        val result = mutableListOf<Atom>()
        source.code.forEach { atom ->
            val def = atom as FunctionDefinition
            val expression = def.copy(body = rewriteAtom(def.body))
            result.add(expression)
        }
        return ParsedSource(source.filename, result)
    }

    private fun rewriteAtom(atom: Atom): Atom =
        when (atom) {
            is Expression -> rewriteExpression(atom)
            // A multi-clause function is lowered to a Match; a `let` (→ `(\ …)`) in a clause
            // body lives in a branch. Mirrors LetRewriter, which also recurses through Match.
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
            // A `Lambda` built by FunctionRewriter from a `match` template can still hold
            // surface `(\ …)` forms (a `unify`/`case` inside the template). Rebuilt only when
            // the body changed, so the node keeps its identity.
            is Lambda -> {
                val body = rewriteAtom(atom.body)
                if (body === atom.body) atom else Lambda(atom.params, atom.arrowType, body, atom.position)
            }
            else -> atom
        }

    private fun rewriteExpression(expression: Expression): Atom {
        if (expression.atoms.isEmpty()) {
            return expression
        }
        // quoted data is left as written — a `(\ …)` in it is a term, not a function
        if (expression.atoms.size == 2 && expression.atoms[0] == PredefinedAtoms.QUOTE) return expression
        return when ((expression.atoms.first() as? Special)?.value) {
            Predefined.LAMBDA -> {
                val (params, body) = expression.atoms.drop(1)
                Lambda(
                    extractFormalParams(params as Expression),
                    null,
                    rewriteAtom(body),
                    expression.position
                )
            }
            else -> {
                val atoms = expression.atoms.map {
                    rewriteAtom(it)
                }
                Expression(atoms, position = expression.position)
            }
        }
    }

    private fun extractFormalParams(expression: Expression): List<Variable> {
        val list = expression.atoms.mapNotNull {
            if (it is Variable) {
                it
            } else {
                messageCollector.add(ExpectVariableButFoundMessage(expression))
                null
            }
        }
        if (list.size != expression.atoms.size) throw RewriteException(expression)
        return list
    }
}