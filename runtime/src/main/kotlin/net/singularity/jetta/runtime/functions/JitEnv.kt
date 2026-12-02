package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.runtime.space.Space

/**
 * A same-JVM JIT-eval environment, so an `eval` runs against the resolved program instead of
 * a system-only context:
 * - [context] — the resolved [Context] that eval'd code is resolved against (via [Context.fork]);
 * - [classLoader] — the loader holding the program's compiled classes, for linking;
 * - [space] — the compile-time space holding the program's rules and facts. With no `.jtsf`
 *   round-trip, `JettaProgram.init` registers this space, and eval'd `match`/dispatch use it.
 */
class JitEnv(val context: Context, val classLoader: ClassLoader, val space: Space)

/**
 * Holds the [JitEnv] active for the current top-level run. The producer of the compiled
 * program (the REPL) installs it around the `__main` invocation and clears it afterwards.
 * A separately launched `jetta` run has none, and [JettaJit] uses a system-only context.
 *
 * One active env at a time; `@Volatile` gives visibility, not multi-writer safety.
 */
object JitEnvRegistry {
    @Volatile
    private var current: JitEnv? = null

    @JvmStatic
    fun install(env: JitEnv) {
        current = env
    }

    @JvmStatic
    fun clear() {
        current = null
    }

    @JvmStatic
    fun current(): JitEnv? = current
}
