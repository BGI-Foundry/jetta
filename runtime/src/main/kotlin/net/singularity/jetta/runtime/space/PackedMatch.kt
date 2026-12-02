package net.singularity.jetta.runtime.space

/**
 * Represents one match: variable assignments as PackedBindings.
 * Bindings are indexed by variable index from VariableSchema.
 *
 * A slot is null when this match leaves the pattern's variable unbound: a pattern sub-term
 * unified with a store variable becomes a space-var substitution
 * ([PackedIndex.getSpaceVarSubstitutions]) and its own variables stay free. `(bar $y)` in the
 * space queried by `(bar (f $z))` binds `$y := (f $z)` and leaves `$z` unbound. Consumers must
 * leave such a variable out of the bindings they produce.
 */
class PackedMatch(
    val bindings: Array<PackedBinding?>
) {
    fun getBinding(variableIndex: Int): PackedBinding? = bindings[variableIndex]

    /**
     * The store position this match was captured from, or -1 when the match binds no
     * variable at all and so points at no fact (a ground pattern, or one whose every
     * variable sits under a store variable). All bindings of a match share one storeIndex —
     * a match always comes from a single stored atom.
     */
    fun storeIndexOrNull(): Int = bindings.firstOrNull { it != null }?.storeIndex ?: -1

    fun size(): Int = bindings.size

    override fun toString(): String {
        return "PackedMatch(bindings=${bindings.contentToString()})"
    }
}