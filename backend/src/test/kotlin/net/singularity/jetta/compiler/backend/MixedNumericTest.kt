package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import kotlin.test.Test
import kotlin.test.assertTrue

/**
 * Integers beside floats in grounded comparisons and remainders. Every answer is metta-repl's
 * (tests/hyperon/h29, h30). A green `invoke` IS the assertion.
 */
class MixedNumericTest : EmitterTestBase() {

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

    /**
     * The integer operand of a Double comparison was pushed as an `int` where `DCMPG` reads a
     * double: ASM could not even compute the frames of `(> 1.5 1)`.
     */
    @Test
    fun `an integer compares with a float by value`() {
        run(
            "MixedCompare",
            """
            !(assertEqualToResult (> 1.5 1) (True))
            !(assertEqualToResult (< 1 1.5) (True))
            !(assertEqualToResult (>= 2 2.0) (True))
            !(assertEqualToResult (<= (/ 1.0 2.0) 1) (True))
            """.trimIndent()
        )
    }

    /** `DCMPG` answers 1 for NaN, which `>`/`>=` took as true. */
    @Test
    fun `NaN compares false under every ordering`() {
        run(
            "NanCompare",
            """
            !(assertEqualToResult (> (/ 0.0 0.0) 1.0) (False))
            !(assertEqualToResult (>= (/ 0.0 0.0) 1.0) (False))
            !(assertEqualToResult (< (/ 0.0 0.0) 1.0) (False))
            !(assertEqualToResult (<= (/ 0.0 0.0) 1.0) (False))
            !(assertEqualToResult (> 1.0 (/ 0.0 0.0)) (False))
            """.trimIndent()
        )
    }

    /** `%` was integer-only: a float operand stopped the compiler on `castIfNeeded Double -> Int`. */
    @Test
    fun `a float remainder keeps the fraction`() {
        run(
            "FloatRemainder",
            """
            !(assertEqualToResult (% 7.5 2) (1.5))
            !(assertEqualToResult (% 7 2.5) (2.0))
            !(assertEqualToResult (% -7.5 2) (-1.5))
            !(assertEqualToResult (% -7 2) (-1))
            !(assertEqualToResult (+ 1 (% 7.5 2)) (2.5))
            """.trimIndent()
        )
    }
}
