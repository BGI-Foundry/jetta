package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import kotlin.test.Test
import kotlin.test.assertTrue

/**
 * A clause that destructures its argument, `(= (f (S $x)) $x)`, is matched structurally against the
 * evaluated argument. Two things made such a function fail verification:
 *
 *  * a sibling clause with a literal, `(= (f 0) zero)`, typed the parameter `Int` through its
 *    `(== $var0 0)` test, while the structural test reads it as a term;
 *  * a pattern written with a function's name, `(= (k (g $x)) $x)`, was resolved as a CALL of `g`,
 *    so the test compared numbers and called `g` on the unbound `$x`.
 *
 * Every answer is metta-repl's (tests/hyperon/h28). A green `invoke` IS the assertion.
 */
class ClausePatternTest : EmitterTestBase() {

    private fun run(name: String, code: String) {
        compile("$name.metta", code, mapImpl, flatMapImpl) { registerExternals(it) }
            .let { (result, messageCollector) ->
                messageCollector.list().forEach(::println)
                assertTrue(messageCollector.list().isEmpty(), "no diagnostics expected")
                val classes = result.toMap().toClasses()
                JettaProgram.init(name)
                classes[name]!!.getMethod("__main").invoke(null)
            }
    }

    @Test
    fun `a structural clause beside a literal clause`() {
        run(
            "ClauseStructLiteral",
            $$"""
            (= (h $x) (S $x))
            (= (f (S $x)) $x)
            (= (f 0) zero)
            !(assertEqualToResult (f (S 3)) (3))
            !(assertEqualToResult (f 0) (zero))
            !(assertEqualToResult (f (h 4)) (4))
            """.trimIndent()
        )
    }

    @Test
    fun `a pattern written with a function's name is data`() {
        run(
            "ClauseCallPattern",
            $$"""
            (= (g $x) (+ $x 1))
            (= (k (g $x)) $x)
            (= (k 0) zero)
            (: n (-> Number Number))
            (= (n $x) (* $x 2))
            (: k2 (-> Number Atom))
            (= (k2 (n $x)) $x)
            !(assertEqualToResult (k (g 3)) ((k 4)))
            !(assertEqualToResult (k 0) (zero))
            !(assertEqualToResult (k2 (n 3)) ((k2 6)))
            """.trimIndent()
        )
    }

    /** The same shape written in a body is a value comparison, not a pattern test. */
    @Test
    fun `an equality in a body compares values`() {
        run(
            "ClauseBodyEquality",
            $$"""
            (= (sq $n) (* $n $n))
            (= (is-sq-of $n $m) (== $n (sq $m)))
            !(assertEqual (is-sq-of 9 3) True)
            !(assertEqual (is-sq-of 8 3) False)
            """.trimIndent()
        )
    }
}
