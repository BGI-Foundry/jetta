package net.singularity.jetta.compiler.frontend.resolve

/**
 * Copy-on-write map view: reads fall through to a shared, read-only [parent];
 * writes are captured in a private local layer and never touch [parent].
 *
 * Used to fork a resolved [Context] for JIT-eval: a fork shares the AOT symbol tables and adds
 * its own entries (the `__evalN` function) locally, so evals cannot affect the shared tables or
 * each other.
 *
 * Not thread-safe for concurrent writes to the same instance; [parent] must be effectively
 * immutable after AOT.
 */
class OverlayMap<K, V>(private val parent: Map<K, V>) : AbstractMutableMap<K, V>() {
    private val local = HashMap<K, V>()

    override fun get(key: K): V? = if (local.containsKey(key)) local[key] else parent[key]

    override fun containsKey(key: K): Boolean = local.containsKey(key) || parent.containsKey(key)

    override fun put(key: K, value: V): V? {
        val previous = get(key)
        local[key] = value
        return previous
    }

    // Removal applies only to the local layer — the shared parent is read-only.
    override fun remove(key: K): V? = if (local.containsKey(key)) local.remove(key) else null

    override val size: Int get() = merged().size

    override val entries: MutableSet<MutableMap.MutableEntry<K, V>>
        get() = merged().entries

    /** Snapshot of parent ∪ local (local wins). Used for iteration only. */
    private fun merged(): LinkedHashMap<K, V> {
        val out = LinkedHashMap<K, V>(parent)
        out.putAll(local)
        return out
    }
}
