package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import kotlin.test.Test
import kotlin.test.assertTrue

/**
 * A parameter declared `Number` holds either kind; arithmetic over it is hyperon's (64-bit
 * integers, integer `/`, a float promotes, a non-number inert). Answers are metta-repl's
 * (tests/hyperon/h33). A green `invoke` IS the assertion.
 */
class DeclaredNumberTest : EmitterTestBase() {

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

    /** Erased to `Atom`, a `Number` was unwrapped by `intValue()`: `(add 0.4 1)` answered 1. */
    @Test
    fun `either kind of number passes through a Number parameter`() {
        run(
            "NumberKinds",
            """
            (: inc (-> Number Number))
            (= (inc ${'$'}x) (+ ${'$'}x 1))
            (: add (-> Number Number Number))
            (= (add ${'$'}a ${'$'}b) (+ ${'$'}a ${'$'}b))
            (: sq (-> Number Number))
            (= (sq ${'$'}x) (* ${'$'}x ${'$'}x))
            !(assertEqualToResult (inc 1) (2))
            !(assertEqualToResult (inc 1.5) (2.5))
            !(assertEqualToResult (add 0.4 1) (1.4))
            !(assertEqualToResult (sq 100000) (10000000000))
            """.trimIndent()
        )
    }

    @Test
    fun `division and ordering over a Number are the runtime's`() {
        run(
            "NumberDivision",
            """
            (: half (-> Number Number))
            (= (half ${'$'}x) (/ ${'$'}x 2))
            (: pos (-> Number Number))
            (= (pos ${'$'}x) (if (> ${'$'}x 0) ${'$'}x 0))
            (: ratio (-> Number Number Number))
            (= (ratio ${'$'}a ${'$'}b) (/ ${'$'}a ${'$'}b))
            !(assertEqualToResult (half 7) (3))
            !(assertEqualToResult (half 7.0) (3.5))
            !(assertEqualToResult (pos 2.5) (2.5))
            !(assertEqualToResult (pos -3) (0))
            !(assertEqualToResult (collapse (ratio 1 0)) (((Error (/ 1 0) DivisionByZero))))
            """.trimIndent()
        )
    }

    /** An untyped symbol is a `Number` too (it has no type to clash with): the sum stays data. */
    @Test
    fun `a symbol in a Number parameter leaves the arithmetic inert`() {
        run(
            "NumberInert",
            """
            (: inc (-> Number Number))
            (= (inc ${'$'}x) (+ ${'$'}x 1))
            !(assertEqualToResult (inc foo) ((+ foo 1)))
            """.trimIndent()
        )
    }
}
