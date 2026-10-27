package net.singularity.jetta.runtime

import java.util.concurrent.ConcurrentHashMap

/**
 * Per-function memoization tables for AOT auto-tabled functions.
 *
 * A tabled function `f` compiles to a wrapper `f` that keys a table on its (boxed)
 * argument list and delegates to `f$impl` only on a miss (see the Emitter's memo-wrapper
 * emission). This turns naive exponential recursion (e.g. `fib`) into O(distinct-args).
 *
 * Soundness is decided by the compiler, which tables only pure, deterministic,
 * state-independent functions with primitive args and result. Cached values are non-null
 * boxed primitives, so a `null` lookup means "miss". Tables live for the JVM process.
 */
object JettaMemo {
    private val tables = ConcurrentHashMap<String, ConcurrentHashMap<Any?, Any?>>()

    @JvmStatic
    fun lookup(fn: String, key: Any?): Any? = tables.getOrPut(fn) { ConcurrentHashMap() }[key]

    @JvmStatic
    fun store(fn: String, key: Any?, value: Any?) {
        tables.getOrPut(fn) { ConcurrentHashMap() }[key] = value
    }
}
