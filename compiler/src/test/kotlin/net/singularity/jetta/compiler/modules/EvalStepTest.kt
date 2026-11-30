package net.singularity.jetta.compiler.modules

import net.singularity.jetta.compiler.Compiler
import net.singularity.jetta.compiler.logger.LogLevel
import org.junit.jupiter.api.io.TempDir
import java.io.File
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals

/**
 * `eval` of an application of a rule-defined function is minimal MeTTa's ONE rewrite. Every answer
 * is metta-repl's (tests/hyperon/h03, h24), up to the order of a bag. A function whose body is
 * itself minimal MeTTa is still run to a value — the divergence h13 records.
 */
class EvalStepTest {

    /** Compiles [code], runs it in a fresh JVM, and answers its printed lines. */
    private fun printed(src: Path, out: Path, name: String, code: String): List<String> {
        val file = File(src.toFile(), "$name.metta").apply { writeText(code.trimIndent()) }
        val compiler = Compiler(
            files = listOf(file.absolutePath),
            outputDir = out.toAbsolutePath().toString(),
            logLevel = LogLevel.ERROR,
        )
        assertEquals(0, compiler.compile(), "compiler returned non-zero for $name")
        val classpath = "${out.toAbsolutePath()}${File.pathSeparator}${System.getProperty("java.class.path")}"
        val proc = ProcessBuilder("java", "-Djetta.dataDir=${out.toAbsolutePath()}", "-cp", classpath, name)
            .redirectErrorStream(true)
            .start()
        val output = proc.inputStream.bufferedReader().readText()
        assertEquals(0, proc.waitFor(), "java exited non-zero. output:\n$output")
        return output.trim().lines()
    }

    /** The rewritten body is data; the arguments go in unevaluated; no matching rule keeps the `eval`. */
    @Test
    fun `eval takes one rewrite and leaves it unreduced`(@TempDir src: Path, @TempDir out: Path) {
        val lines = printed(
            src, out, "OneStep",
            $$"""
                (= (ff) (gg))
                (= (gg) 42)
                (= (k 1) one)
                (= (k 2) (k 1))
                (= (h) 1)
                (= (g $x) (* $x 3))
                (: num (-> Number Number))
                (= (num $x) $x)
                !(println! (eval (ff)))
                !(println! (function (chain (eval (ff)) $r (return $r))))
                !(println! (eval (g (h))))
                !(println! (eval (num a)))
                !(println! (eval (k 3)))
                !(println! (let $y 2 (eval (k $y))))
            """,
        )
        assertEquals(listOf("(gg)", "(gg)", "(* (h) 3)", "a", "(eval (k 3))", "(k 1)"), lines)
    }

    /** The step is the space's answer, so a rule added at run time is stepped too, every match answering. */
    @Test
    fun `eval steps a rule added at run time and every matching rule`(@TempDir src: Path, @TempDir out: Path) {
        val lines = printed(
            src, out, "RuntimeRule",
            $$"""
                (= (h) 1)
                (= (h) 2)
                !(add-atom &self (= (g2 $x) (* $x 3)))
                !(println! (eval (g2 2)))
                !(println! (collapse (eval (h))))
            """,
        )
        assertEquals(listOf("(* 2 3)", "(1 2)"), lines)
    }
}
