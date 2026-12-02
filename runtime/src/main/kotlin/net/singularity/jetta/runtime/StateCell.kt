package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom

/**
 * A mutable state cell — the thing `new-state` creates and `change-state!` mutates. Wrapped
 * in a `Grounded` so it is a first-class atom that can be bound to a token via `bind!` and
 * read with `get-state`. Reference identity matters: two `new-state` calls yield distinct
 * cells even for the same initial value.
 */
class StateCell(@Volatile var value: Atom) {
    override fun toString(): String = "(State $value)"

    /**
     * Two states are equal when they hold equal values, even as distinct cells, as in hyperon
     * (`(assertEqual (get-token) (new-state (A B)))` holds). Identity still decides what
     * `change-state!` mutates.
     */
    override fun equals(other: Any?): Boolean = this === other || (other is StateCell && other.value == value)

    /**
     * Deliberately constant: [value] is mutable, and hashing it would move a state atom between
     * buckets of a live space index on `change-state!`.
     */
    override fun hashCode(): Int = STATE_HASH

    private companion object {
        private const val STATE_HASH = 0x57A7E
    }
}
