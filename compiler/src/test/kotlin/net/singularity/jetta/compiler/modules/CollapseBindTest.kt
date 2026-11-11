package net.singularity.jetta.compiler.modules

import net.singularity.jetta.compiler.Compiler
import net.singularity.jetta.compiler.logger.LogLevel
import org.junit.jupiter.api.io.TempDir
import java.io.File
import java.nio.file.Path
import kotlin.test.Test
import kotlin.test.assertEquals

/**
 * Minimal MeTTa's `collapse-bind` / `superpose-bind` and what the library builds on them, with the
 * library linked. Every answer is metta-repl's (tests/hyperon/h23), up to the order of a bag.
 * `type-cast` answered `(Error a BadType)` for a declared type before: `collapse-bind` did not
 * exist, the lift split `(eval (get-type …))` out of it, and the inner `get-type` with its space
 * argument was data.
 */
class CollapseBindTest {

    /** Compiles [code] with the library linked, runs it in a fresh JVM, and answers its printed lines. */
    private fun printed(src: Path, out: Path, name: String, code: String): List<String> {
        val file = File(src.toFile(), "$name.metta").apply { writeText(code.trimIndent()) }
        val compiler = Compiler(
            files = listOf(file.absolutePath),
            outputDir = out.toAbsolutePath().toString(),
            logLevel = LogLevel.ERROR,
            autoImportStdlib = true,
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

    /** A held `Atom` argument reaches the barrier as a term, so `eval` inside it yields every result. */
    @Test
    fun `collapse-bind takes the whole bag of a held argument`(@TempDir src: Path, @TempDir out: Path) {
        val lines = printed(
            src, out, "WholeBag",
            $$"""
                (= (f) 1)
                (= (f) 2)
                (: cbq (-> Atom Atom))
                (= (cbq $a) (function (chain (collapse-bind (eval $a)) $c (return (quote $c)))))
                (: sb (-> Atom Atom))
                (= (sb $a) (function (chain (collapse-bind (eval $a)) $c (chain (superpose-bind $c) $e (return $e)))))
                !(println! (cbq (f)))
                !(println! (cbq (superpose ())))
                !(println! (msort (collapse (sb (f)))))
            """,
        )
        assertEquals(listOf("(quote ((1 {  }) (2 {  })))", "(quote ())", "(1 2)"), lines)
    }

    /** `type-cast` over a symbol with two declared types; `(get-type a &self)` is reached through `eval`. */
    @Test
    fun `type-cast accepts every declared type`(@TempDir src: Path, @TempDir out: Path) {
        val lines = printed(
            src, out, "TypeCast",
            $$"""
                (: a A)
                (: a B)
                !(println! (type-cast a B &self))
                !(println! (type-cast a A &self))
                !(println! (collapse (type-cast a C &self)))
            """,
        )
        assertEquals(listOf("a", "a", "((Error a BadType))"), lines)
    }

    /**
     * `map-atom` holds its template (`sealed` takes it as a term), so a multivalued call in it is
     * not lifted out where `$pair` is unbound; and `eval` of the substituted template reduces the
     * program's own functions.
     */
    @Test
    fun `map-atom evaluates its template per element`(@TempDir src: Path, @TempDir out: Path) {
        val lines = printed(
            src, out, "MapAtom",
            $$"""
                (= (g $x) (+ $x 1))
                !(println! (map-atom (1 2) $x (g $x)))
                !(println! (map-atom ((A 1) (B 2)) $pair (eval (first-from-pair $pair))))
                !(println! (let $t (cons-atom g (5)) (metta $t %Undefined% &self)))
            """,
        )
        assertEquals(listOf("(2 3)", "(A B)", "6"), lines)
    }
}
