package net.singularity.jetta.runtime

/**
 * Runs a compiled program on a thread with a large stack.
 *
 * Minimal MeTTa is continuation-passing (`chain`/`unify`/`function` nest lambdas). The reference
 * runs it on an explicit heap stack; JeTTa compiles the lambdas to JVM frames with no tail calls,
 * so recursion depth is bounded by the thread's stack. The size is reserved address space, not
 * committed memory. Override with `-Djetta.stackSize=<bytes|NNNk|NNNm|NNNg>`; `0` keeps the
 * platform default and runs on the calling thread.
 *
 * The program's thread-local [Matcher] stack lives on that thread; the context class loader is
 * carried over so `JettaProgram.init` can resolve the program's classes.
 */
object DeepStack {

    const val STACK_SIZE_PROPERTY = "jetta.stackSize"

    // Enough for hyperon's `he_minimalmetta` (70000 recursive steps, just over 128 MB) while
    // keeping a runaway recursion's time to overflow bounded.
    private const val DEFAULT_STACK_BYTES = 256L * 1024 * 1024

    /**
     * Bytes of stack per MeTTa call level, for turning a `max-stack-depth` into a thread stack
     * size: a small recursive function takes ~233 bytes/level, given a 4x margin because frames
     * grow with locals and erring generous only lets a runaway recursion run a little longer.
     */
    private const val BYTES_PER_CALL = 1024L

    /**
     * The floor a sized stack is clamped to, so a small bound still leaves room to load a space
     * and run the reducer rather than overflowing inside the runtime.
     */
    private const val MIN_SIZED_BYTES = 512L * 1024

    /**
     * The stack size for a program that asked for [maxCalls] levels of recursion, clamped to
     * [MIN_SIZED_BYTES] below and to the default above (the pragma only bounds). An explicit
     * `-Djetta.stackSize` wins over the program's pragma.
     */
    fun stackBytesFor(maxCalls: Int): Long {
        if (System.getProperty(STACK_SIZE_PROPERTY) != null) return stackBytes()
        val wanted = maxCalls.toLong() * BYTES_PER_CALL
        return wanted.coerceIn(MIN_SIZED_BYTES, DEFAULT_STACK_BYTES)
    }

    fun stackBytes(): Long {
        val raw = System.getProperty(STACK_SIZE_PROPERTY)?.trim()?.lowercase() ?: return DEFAULT_STACK_BYTES
        val scale = when {
            raw.endsWith("g") -> 1024L * 1024 * 1024
            raw.endsWith("m") -> 1024L * 1024
            raw.endsWith("k") -> 1024L
            else -> 1L
        }
        val digits = if (scale == 1L) raw else raw.dropLast(1)
        return digits.toLongOrNull()?.times(scale) ?: DEFAULT_STACK_BYTES
    }

    /**
     * Run [body] on a deep-stacked thread and wait for it. Anything it throws is rethrown here
     * unwrapped, exactly as from a direct call.
     */
    @JvmStatic
    fun run(body: Runnable) = run(body, 0L)

    /**
     * As [run], but abandons the program after [timeoutMillis] (0 = wait forever) and throws
     * [TimeoutException]. The daemon thread is left running: a JVM thread cannot be stopped safely.
     */
    @JvmStatic
    fun run(body: Runnable, timeoutMillis: Long) = run(body, timeoutMillis, stackBytes())

    /**
     * As [run], but on a stack of exactly [bytes] — the size a program's own `max-stack-depth`
     * computed, rather than the default this JVM would pick.
     */
    @JvmStatic
    fun run(body: Runnable, timeoutMillis: Long, bytes: Long) {
        if (bytes <= 0L && timeoutMillis <= 0L) {
            body.run()
            return
        }
        var failure: Throwable? = null
        val loader = Thread.currentThread().contextClassLoader
        val thread = Thread(null, {
            try {
                body.run()
            } catch (t: Throwable) {
                failure = t
            }
        }, "jetta-main", bytes)
        thread.contextClassLoader = loader
        // Daemon so a runaway program cannot keep the JVM alive after its caller gives up on it.
        thread.isDaemon = true
        thread.start()
        // Uninterruptible join: report the program's own result, not a spurious interrupt.
        var interrupted = false
        val deadline = if (timeoutMillis > 0L) System.currentTimeMillis() + timeoutMillis else 0L
        while (true) {
            try {
                if (deadline == 0L) {
                    thread.join()
                } else {
                    val left = deadline - System.currentTimeMillis()
                    if (left > 0) thread.join(left)
                }
                break
            } catch (_: InterruptedException) {
                interrupted = true
            }
        }
        if (interrupted) Thread.currentThread().interrupt()
        if (thread.isAlive) throw TimeoutException(timeoutMillis)
        failure?.let { throw it }
    }

    /** The program was still running when its caller's deadline passed. */
    class TimeoutException(millis: Long) :
        RuntimeException("program did not finish within ${millis}ms")

    /**
     * Entry point the generated `main(String[])` calls: locate the program's own `__main` and run
     * it deep-stacked. Reflective because `__main`'s descriptor varies with the last run's type.
     *
     * A [MettaError] (a top-level run answered `(Error …)`) is printed as the error term, as the
     * reference prints it, but exits with status 1 where the reference exits 0, so shells and CI
     * notice. Hosts that invoke `__main` themselves see the [MettaError] directly.
     */
    @JvmStatic
    fun runMain(className: String) = runMain(className, stackBytes())

    /**
     * As [runMain], for a program with a literal `(pragma! max-stack-depth N)`: the stack is sized
     * for N calls ([stackBytesFor]) so the JVM enforces the bound with no per-call counter, and
     * `Errors.stackOverflow` turns the overflow into `(Error <run> StackOverflow)`.
     */
    @JvmStatic
    fun runMain(className: String, maxCalls: Int) = runMain(className, stackBytesFor(maxCalls))

    private fun runMain(className: String, bytes: Long) {
        val loader = Thread.currentThread().contextClassLoader ?: DeepStack::class.java.classLoader
        val entry = Class.forName(className, true, loader).getMethod("__main")
        try {
            run({
                try {
                    entry.invoke(null)
                } catch (e: java.lang.reflect.InvocationTargetException) {
                    throw e.targetException ?: e
                }
            }, 0L, bytes)
        } catch (e: MettaError) {
            System.err.println(e.error)
            kotlin.system.exitProcess(1)
        }
    }
}
