package net.singularity.jetta.runtime.space

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression

interface Space {
    fun add(expression: Expression)

    /**
     * Delegate this space's queries into [space] as well — what `import!` does, as in the
     * reference: the imported module stays in its own space and is read through. Its atoms answer
     * `match &self` and `:` lookups, while [getOwnAtoms] and `remove-atom` see only own atoms.
     *
     * Delegation is transitive, deduplicated by identity (a diamond import is read once) and
     * cycle-safe.
     */
    fun addDelegate(space: Space)

    /**
     * Remove the first stored atom structurally equal to [expression]. Returns whether one
     * was found and removed. Backs the `remove-atom` built-in.
     */
    fun remove(expression: Expression): Boolean

    /** Snapshot of every atom this space can see — its own, then those it delegates to. */
    fun getAtoms(): List<Expression>

    /**
     * Snapshot of the atoms this space OWNS — [getAtoms] without what it reads through an
     * `import!`. Backs the `get-atoms` built-in; see [addDelegate].
     */
    fun getOwnAtoms(): List<Expression>

    fun mkIndex(patterns: List<Expression>)

    fun contains(id: Int): Boolean

    fun match(src: Expression, dst: Atom): List<Atom>

    fun chunks(numberOfChunks: Int): List<Iterator<Expression>>
}
