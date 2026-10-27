package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.FunctionDefinition
import net.singularity.jetta.compiler.frontend.ir.Lambda
import net.singularity.jetta.compiler.frontend.ir.Match
import net.singularity.jetta.compiler.frontend.ir.PredefinedAtoms
import net.singularity.jetta.compiler.frontend.ir.isQuoteHead
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.resolve.isMultivalued
import net.singularity.jetta.compiler.frontend.resolve.isShadowedByRuntime

class MarkMultivaluedFunctionsRewriter(val functions: MutableMap<String, FunctionDefinition>) : Rewriter {
    companion object {
        // Non-determinism barriers — see CanonicalFormRewriter.BARRIER_FUNCTIONS.
        private val BARRIER_FUNCTIONS = setOf("collapse", "assertEqual", "assertEqualToResult", "msort", "once", "unique")
    }

    override fun rewrite(source: ParsedSource): ParsedSource {
        source.code.forEach {
            val def = it as FunctionDefinition
            functions[def.name] = def
        }
        // A fixpoint: a caller becomes multivalued when any callee does, at any depth and in any
        // source order. Marking is monotone, so this terminates.
        val definitions = source.code.filterIsInstance<FunctionDefinition>()
        do {
            var changed = false
            definitions.forEach {
                if (!it.isMultivalued() && checkAtom(it.body)) {
                    it.annotations.add(PredefinedAtoms.MULTIVALUED)
                    changed = true
                }
            }
        } while (changed)
        return source
    }

    private fun checkAtom(atom: Atom): Boolean {
        when (atom) {
            is Expression -> {
                if (atom.atoms.isEmpty()) return false
                // `quote` is inert data: its result is the single quoted atom. Mirrors the quote
                // boundary in CanonicalFormRewriter's lift pass.
                if (atom.atoms[0].isQuoteHead()) return false
                // Non-determinism barriers consume the whole bag of their arguments, so a
                // multivalued call inside them does not make the caller multivalued.
                if ((atom.atoms[0] as? Symbol)?.name in BARRIER_FUNCTIONS) return false
                // A `let` is an immediately applied lambda by now (LetRewriter and LambdaRewriter
                // run upstream), so a lambda in HEAD position is followed into its body. A lambda
                // in an argument slot is a value: its bag belongs to whoever applies it.
                (atom.atoms[0] as? Lambda)?.let { if (checkAtom(it.body)) return true }
                (atom.atoms[0] as? Symbol)?.let {
                    // A rule shadowed by a runtime function is unreachable: every call site gets
                    // the builtin, so the builtin's valuedness counts, not the rule's.
                    // Guarded by arity, as `CanonicalFormRewriter.isMultivaluedHead` is: a call of
                    // the wrong arity stays inert data in `Context.resolveAtom`, and the two passes
                    // must agree.
                    functions[it.name]?.takeUnless { def -> def.isShadowedByRuntime() }
                        ?.takeIf { def -> def.params.size == atom.atoms.size - 1 }?.let { def ->
                        if (def.isMultivalued()) {
                            return true
                        }
                    }
                    // A resolved multivalued system function (e.g. match).
                    if (atom.resolved?.isMultiValued == true) {
                        return true
                    }
                }
                atom.atoms.drop(1).forEach {
                    if (checkAtom(it)) return true
                }
                return false
            }
            // A multi-clause function's body is a `Match`: the function answers whatever the
            // branch it takes answers, so a branch BODY that yields a bag makes it multivalued.
            // The conditions are guards, not results.
            is Match -> return atom.branches.any { checkAtom(it.body) }
            else -> return false
        }
    }
}