package net.singularity.jetta.test

import net.singularity.jetta.compiler.Compiler
import net.singularity.jetta.compiler.logger.LogLevel
import net.singularity.jetta.runtime.DeepStack
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.MettaError
import java.io.ByteArrayOutputStream
import java.io.File
import java.io.PrintStream
import java.lang.reflect.InvocationTargetException
import java.net.URLClassLoader
import java.nio.file.Files

/**
 * Orchestrates a compatibility run over a directory of `.metta` files.
 *
 * For each file the runner compiles it in isolation (fresh temp directory, fresh classloader),
 * invokes its generated entry method, classifies the outcome, and combines the result with
 * any matching entry from the supplied `xfail` map.
 *
 * The runner is sequential: compiled programs share static runtime state (`JettaProgram`'s
 * space registry, `Matcher`'s thread-local binding stack).
 */
class JettaTestRunner {

    /**
     * Walk [directory], pick up every `.metta` file (recursively), run each one, and return
     * the aggregated [RunSummary]. Files that are referenced as `import!` targets by other
     * files in the same suite are excluded — they are modules, not standalone tests, and
     * their atoms participate via their importers. The walk order is sorted by absolute
     * path so reports are stable across invocations.
     *
     * @param directory the suite root; an exception is thrown if it does not exist or is not a directory.
     * @param xfail map from suite-relative path to the `xfail` entry for that test, if any.
     */
    fun run(directory: File, xfail: Map<String, XfailEntry>): RunSummary {
        require(directory.exists() && directory.isDirectory) {
            "Test directory does not exist or is not a directory: ${directory.absolutePath}"
        }

        val allFiles = directory
            .walkTopDown()
            .filter { it.isFile && it.extension == "metta" }
            .sortedBy { it.absolutePath }
            .toList()

        val moduleOnlyNames = ImportGraph.importedNames(allFiles)
        val entryFiles = allFiles.filter { it.nameWithoutExtension !in moduleOnlyNames }

        val entries = entryFiles.map { runSingle(it, directory, xfail) }
        return RunSummary(entries)
    }

    /**
     * Compile and execute one source file, returning a [ReportEntry].
     *
     * Compiles into a per-test temp directory, removed in `finally`. `System.out` / `System.err`
     * are redirected into per-test buffers so all output ends up in the report.
     *
     * The compile call is caught separately from [invokeMain]: a `Throwable` from `compile()` is
     * a `COMPILE_FAIL`, one from the running program a `RUN_EXCEPTION`.
     */
    private fun runSingle(sourceFile: File, root: File, xfail: Map<String, XfailEntry>): ReportEntry {
        val relative = sourceFile.relativeTo(root).path
        val xfailEntry = xfail[relative]
        val outputDir = Files.createTempDirectory("jetta-test-").toFile()

        val stdout = ByteArrayOutputStream()
        val stderr = ByteArrayOutputStream()
        val originalOut = System.out
        val originalErr = System.err

        var status: TestStatus
        var message: String

        try {
            System.setOut(PrintStream(stdout))
            System.setErr(PrintStream(stderr))

            val compiler = Compiler(
                files = listOf(sourceFile.absolutePath),
                outputDir = outputDir.absolutePath,
                logLevel = LogLevel.ERROR,
            )
            val compileResult = runCatching { compiler.compile() }
            val outcome: Pair<TestStatus, String> = when {
                compileResult.isFailure -> {
                    val t = compileResult.exceptionOrNull()!!
                    Pair(
                        TestStatus.COMPILE_FAIL,
                        "Compiler crashed: ${t::class.qualifiedName}: ${t.message ?: ""}",
                    )
                }
                compileResult.getOrThrow() != 0 -> {
                    Pair(TestStatus.COMPILE_FAIL, "Compiler exit code ${compileResult.getOrThrow()}")
                }
                else -> invokeMain(outputDir, sourceFile.nameWithoutExtension)
            }
            status = outcome.first
            message = outcome.second
        } catch (t: Throwable) {
            // A failure outside compile/run (e.g. stream redirection) still yields a report entry.
            status = TestStatus.RUN_EXCEPTION
            message = "Test runner internal error: ${t::class.qualifiedName}: ${t.message}"
        } finally {
            System.setOut(originalOut)
            System.setErr(originalErr)
            try {
                outputDir.deleteRecursively()
            } catch (_: Throwable) {
                // Best-effort cleanup; never fail the run on temp-dir removal issues.
            }
        }

        val combinedOutput = buildString {
            val o = stdout.toString()
            val e = stderr.toString()
            if (o.isNotEmpty()) append(o)
            if (e.isNotEmpty()) {
                if (isNotEmpty()) append("\n--- stderr ---\n")
                append(e)
            }
        }

        val classification = classify(status, xfailEntry)
        return ReportEntry(
            file = relative,
            status = status,
            classification = classification,
            message = message,
            output = combinedOutput,
            xfailReason = xfailEntry?.let { "${it.expectedStatus}:${it.reasonCode}" },
        )
    }

    /**
     * Load the generated entry class via a fresh [URLClassLoader], find a parameterless
     * `main` (or `__main`) method, and invoke it. Returns the resulting [TestStatus] and
     * a short human-readable message.
     *
     * A fresh child classloader over [outputDir] gives each test fresh static state of its own
     * generated class.
     */
    private fun invokeMain(outputDir: File, programName: String): Pair<TestStatus, String> {
        val classLoader = URLClassLoader(arrayOf(outputDir.toURI().toURL()), javaClass.classLoader)
        val mainClass = try {
            classLoader.loadClass(programName)
        } catch (e: ClassNotFoundException) {
            return TestStatus.RUN_EXCEPTION to "Generated class not found: $programName"
        }
        // Prefer a 0-arg `main`, then `__main`, then JVM-style `main(String[])`. A program with
        // none of them is reported as such rather than passing silently.
        val method = mainClass.methods.firstOrNull { it.name == "main" && it.parameterCount == 0 }
            ?: mainClass.methods.firstOrNull { it.name == "__main" && it.parameterCount == 0 }
            ?: mainClass.methods.firstOrNull {
                it.name == "main" && it.parameterCount == 1 && it.parameterTypes[0] == Array<String>::class.java
            }
            ?: return TestStatus.RUN_EXCEPTION to "No main/__main entry point on class $programName"

        // Generated __main calls JettaProgram.init(className) which resolves
        // <className>.manifest.json in dataDir; point it at our temp output dir.
        JettaProgram.setDataDir(outputDir.toPath())

        // JettaProgram.init resolves the classes named in `<program>.jctx` through the context
        // loader, and the app loader cannot see this per-run URLClassLoader.
        val savedContextLoader = Thread.currentThread().contextClassLoader
        Thread.currentThread().contextClassLoader = classLoader
        return try {
            // Deep-stacked, as the generated `main` runs it. DeepStack rethrows whatever the
            // program threw.
            DeepStack.run({
                try {
                    if (method.parameterCount == 0) method.invoke(null)
                    else method.invoke(null, emptyArray<String>())
                } catch (e: InvocationTargetException) {
                    throw e.targetException ?: e
                }
            }, runTimeoutMillis())
            TestStatus.PASS to "OK"
        } catch (e: InvocationTargetException) {
            // Reflection wraps the underlying throwable; unwrap once so AssertionError is
            // distinguishable from arbitrary RuntimeException.
            when (val cause = e.targetException ?: e) {
                is AssertionError -> TestStatus.ASSERT_FAIL to (cause.message ?: cause.toString())
                is MettaError -> TestStatus.ERROR_TERM to "${cause.error}"
                else -> TestStatus.RUN_EXCEPTION to "${cause::class.qualifiedName}: ${cause.message ?: ""}"
            }
        } catch (t: Throwable) {
            // DeepStack rethrows the program's throwable unwrapped, so assertions land here too.
            // Anything else is a class-loading or verification failure, or a timeout.
            when (t) {
                is AssertionError -> TestStatus.ASSERT_FAIL to (t.message ?: t.toString())
                // A top-level `(Error …)` ended the program early, as in the reference: a failure.
                is MettaError -> TestStatus.ERROR_TERM to "${t.error}"
                is DeepStack.TimeoutException -> TestStatus.RUN_EXCEPTION to "timeout: ${t.message}"
                else -> TestStatus.RUN_EXCEPTION to "${t::class.qualifiedName}: ${t.message ?: ""}"
            }
        } finally {
            Thread.currentThread().contextClassLoader = savedContextLoader
        }
    }

    /**
     * How long a single program may run before it is abandoned: some programs do not terminate,
     * and on a [DeepStack] thread a runaway recursion takes minutes to overflow. Override with
     * `-Djetta.testTimeoutSeconds`; 0 waits forever.
     */
    private fun runTimeoutMillis(): Long =
        (System.getProperty("jetta.testTimeoutSeconds")?.toLongOrNull() ?: 30L) * 1000L
}
