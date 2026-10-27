package net.singularity.jetta.runtime.space

import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.space.atoms.SAtom
import net.singularity.jetta.runtime.space.atoms.toSAtom

class IndexerImpl(val pattern: Expression) : Indexer {

    private val schema: VariableSchema = VariableSchema.fromPattern(pattern)
    private val packedMatches = mutableListOf<PackedMatch>()
    private val spaceVarSubstitutions = mutableListOf<Map<String, SAtom>>()
    private var cachedSpace: SpaceImpl? = null

    override fun match(expr: Expression, bindings: Bindings): Boolean {
        if (!matchAndUnify(expr, bindings)) {
            bindings.clear()
            return false
        }
        return true
    }

    private fun matchAndUnify(expr: Expression, bindings: Bindings): Boolean {
        if (pattern.atoms.size != expr.atoms.size) return false
        repeat(pattern.atoms.size) {
            when (val atom = pattern.atoms[it]) {
                is Symbol -> {
                    when (val a = expr.atoms[it]) {
                        is Symbol -> if (a.name != atom.name) return false
                        is Variable -> {
                            // Space variable unifies with pattern symbol — always matches
                        }
                        else -> return false
                    }
                }

                is Expression -> {
                    val a = expr.atoms[it]
                    if (a is Variable) {
                        // Space variable unifies with pattern expression
                    } else if (a !is Expression) {
                        return false
                    } else {
                        val indexer = IndexerImpl(atom)
                        if (!indexer.matchAndUnify(a, bindings)) return false
                    }
                }

                is Variable -> {
                    val a = expr.atoms[it].toSAtom()
                    val b = bindings[atom.name]
                    if (b == null) {
                        bindings[atom.name] = expr.atoms[it].toSAtom()
                    } else {
                        if (a != b) {
                            return false
                        }
                    }
                }

                is Grounded<*> -> {
                    val a = expr.atoms[it]
                    if (a is Variable) {
                        // Space variable unifies with pattern grounded value
                    } else if (a !is Grounded<*>) {
                        return false
                    } else if (a.value != atom.value) {
                        return false
                    }
                }

                else -> return false
            }
        }
        return true
    }

    override fun index(space: Space, expr: Expression) {
        require(space is SpaceImpl) { "Space must be SpaceImpl for packed indexing" }

        cachedSpace = space

        packedMatches.clear()
        spaceVarSubstitutions.clear()

        // The trie yields a structurally compatible superset in ascending store order;
        // tryMatch enforces cross-position variable consistency.
        for (storeIndex in space.candidateIndices(pattern)) {
            tryMatch(space.storeAt(storeIndex), storeIndex, space)?.let { (match, subs) ->
                packedMatches.add(match)
                spaceVarSubstitutions.add(subs)
            }
        }
    }

    /**
     * Fold one newly added store atom into this index without re-scanning the store (called
     * by [SpaceImpl.add]). [storeIndex] must be the atom's real store position, since the
     * [PackedBinding]s resolve through it. No-op when the atom does not match.
     */
    fun indexOne(space: SpaceImpl, expr: Expression, storeIndex: Int) {
        cachedSpace = space
        tryMatch(expr, storeIndex, space)?.let { (match, subs) ->
            packedMatches.add(match)
            spaceVarSubstitutions.add(subs)
        }
    }

    private fun tryMatch(expr: Expression, storeIndex: Int, space: SpaceImpl): Pair<PackedMatch, Map<String, SAtom>>? {
        val bindings = Array<PackedBinding?>(schema.size()) { null }
        val spaceVarBindings = mutableMapOf<String, SAtom>()
        val varAliases = mutableMapOf<String, SAtom>()

        if (matchAndCapture(pattern, expr, storeIndex, intArrayOf(), bindings, space, spaceVarBindings, varAliases)) {
            // A store variable that met a pattern variable is bound only weakly, where nothing
            // concrete was found for it: in `(implies ($P $x) (Green Sam))` against
            // `(implies (Frog $x) (Green $x))`, store `$x` meets pattern `$x` and also `Sam`,
            // and `Sam` is the answer.
            varAliases.forEach { (name, alias) -> spaceVarBindings.putIfAbsent(name, alias) }
            // Slots may stay null: a pattern sub-term unified with a store variable leaves its
            // own variables free (see [PackedMatch]).
            return PackedMatch(bindings) to spaceVarBindings
        }

        return null
    }

    private fun matchAndCapture(
        patternExpr: Expression,
        expr: Expression,
        storeIndex: Int,
        currentPath: IntArray,
        bindings: Array<PackedBinding?>,
        space: SpaceImpl,
        spaceVarBindings: MutableMap<String, SAtom>,
        varAliases: MutableMap<String, SAtom>
    ): Boolean {
        if (patternExpr.atoms.size != expr.atoms.size) return false

        patternExpr.atoms.indices.forEach { i ->
            val patternAtom = patternExpr.atoms[i]
            val exprAtom = expr.atoms[i]
            val newPath = currentPath + i

            when (patternAtom) {
                is Variable -> {
                    // Variable against variable: the store's variable is bound to the pattern's
                    // too, so a template written in the store's variables renders, e.g. `$var` in
                    // `(= ((lambda $var $body) $arg) (let $var $arg $body))`. First alias wins and
                    // never fails the match: one store variable may meet several pattern variables
                    // (`(= (f $x) $x)` against `(= (f $a) $r)`).
                    if (exprAtom is Variable) {
                        varAliases.putIfAbsent(exprAtom.name, patternAtom.toSAtom())
                    }
                    val varIndex = schema.getIndex(patternAtom.name)
                    val existing = bindings[varIndex]
                    val current = PackedBinding(storeIndex, newPath)

                    if (existing == null) {
                        bindings[varIndex] = current
                    } else {
                        val existingValue = space.extractAtom(existing)
                        val currentValue = space.extractAtom(current)
                        if (existingValue != currentValue) {
                            return false
                        }
                    }
                }

                is Symbol -> {
                    if (exprAtom is Variable) {
                        val patternSAtom = patternAtom.toSAtom()
                        val existing = spaceVarBindings[exprAtom.name]
                        if (existing == null) {
                            spaceVarBindings[exprAtom.name] = patternSAtom
                        } else if (existing != patternSAtom) {
                            return false
                        }
                    } else if (exprAtom !is Symbol || exprAtom.name != patternAtom.name) {
                        return false
                    }
                }

                is Expression -> {
                    if (exprAtom is Variable) {
                        val patternSAtom = patternAtom.toSAtom()
                        val existing = spaceVarBindings[exprAtom.name]
                        if (existing == null) {
                            spaceVarBindings[exprAtom.name] = patternSAtom
                        } else if (existing != patternSAtom) {
                            return false
                        }
                    } else if (exprAtom !is Expression) {
                        return false
                    } else if (!matchAndCapture(patternAtom, exprAtom, storeIndex, newPath, bindings, space, spaceVarBindings, varAliases)) {
                        return false
                    }
                }

                is Grounded<*> -> {
                    if (exprAtom is Variable) {
                        val patternSAtom = patternAtom.toSAtom()
                        val existing = spaceVarBindings[exprAtom.name]
                        if (existing == null) {
                            spaceVarBindings[exprAtom.name] = patternSAtom
                        } else if (existing != patternSAtom) {
                            return false
                        }
                    } else if (exprAtom !is Grounded<*> || exprAtom.value != patternAtom.value) {
                        return false
                    }
                }

                is Special -> {
                    // Specials (`:`, `=`, `@`, `->`) can appear as plain data in space facts,
                    // e.g. `(: = (Green Sam) T)`; they unify like Symbols.
                    if (exprAtom is Variable) {
                        val patternSAtom = patternAtom.toSAtom()
                        val existing = spaceVarBindings[exprAtom.name]
                        if (existing == null) {
                            spaceVarBindings[exprAtom.name] = patternSAtom
                        } else if (existing != patternSAtom) {
                            return false
                        }
                    } else if (exprAtom !is Special || exprAtom.value != patternAtom.value) {
                        return false
                    }
                }

                else -> return false
            }
        }

        return true
    }

    override fun match(): List<Bindings> {
        val space = cachedSpace
            ?: throw IllegalStateException("Indexer must be indexed with a space before calling match()")

        return getPackedIndex().resolveAll(space)
    }

    fun getPackedIndex(): PackedIndex {
        return PackedIndex(schema, packedMatches.toList(), spaceVarSubstitutions.toList())
    }

    /**
     * Does this index hold nothing? Answered without [getPackedIndex], which copies both
     * backing lists: skipping a delegated space must cost only a field read.
     */
    internal fun isEmptyIndex(): Boolean = packedMatches.isEmpty()

    /**
     * The delegated spaces' indexes for this pattern and the delegation epoch they were
     * resolved at; owned by [SpaceImpl.delegateQueries]. Holding the delegates' live indexers
     * keeps atoms later added to a module visible.
     */
    internal var delegateQueries: List<DelegateQuery> = emptyList()
    internal var delegateEpoch: Long = -1
}