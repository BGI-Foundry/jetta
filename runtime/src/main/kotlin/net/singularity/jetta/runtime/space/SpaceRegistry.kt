package net.singularity.jetta.runtime.space

import java.util.concurrent.ConcurrentHashMap

/**
 * Process-wide registry mapping [SpaceId] to live [Space] instances.
 *
 * Thread safety: backed by [ConcurrentHashMap], so registration and lookup need no external
 * synchronization; the [SpaceImpl]s themselves are not thread-safe.
 */
object SpaceRegistry {
    private val spaces = ConcurrentHashMap<SpaceId, Space>()

    /** Register [space] under [id], replacing any existing entry for that id. */
    fun register(id: SpaceId, space: Space) {
        spaces[id] = space
    }

    /** Return the space registered under [id], or `null` if no registration exists. */
    fun get(id: SpaceId): Space? = spaces[id]

    /**
     * Return the existing entry for [id] or, when missing, create an empty [SpaceImpl],
     * register it under [id], and return it (e.g. before `init`, in tests or the REPL).
     */
    fun getOrCreate(id: SpaceId): Space =
        spaces.getOrPut(id) { SpaceImpl() }

    /** Drop every registration. Used by `JettaProgram.init` between programs and by tests. */
    fun reset() {
        spaces.clear()
    }
}
