package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.MettaError
import java.lang.reflect.InvocationTargetException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

/**
 * An integer literal is hyperon's i64, a Long; Int comes only from a declaration, where a
 * literal that fits is narrowed at compile time. Answers are metta-repl's (tests/hyperon/h34).
 */
class IntegerKindTest : EmitterTestBase() {
    private fun String.d() = replace('_', '$')

    private fun run(name: String, code: String): Any? =
        compile("$name.metta", code.d(), mapImpl, flatMapImpl) { registerExternals(it) }
            .let { (result, messageCollector) ->
                messageCollector.list().forEach(::println)
                assertTrue(messageCollector.list().isEmpty(), "no diagnostics expected")
                val classes = result.toMap().toClasses()
                JettaProgram.init(name)
                classes[name]!!.getMethod("__main").invoke(null)
            }

    /** Int arithmetic wrapped at 2^31: `(* 100000 100000)` was 1410065408, `(pow2 40)` 0. */
    @Test
    fun `untyped integer arithmetic is 64-bit`() {
        run(
            "Wide",
            """
            (= (sq _x) (* _x _x))
            (= (pow2 _n) (if (== _n 0) 1 (* 2 (pow2 (- _n 1)))))
            (val 5000000000)
            !(assertEqualToResult (* 100000 100000) (10000000000))
            !(assertEqualToResult (sq 100000) (10000000000))
            !(assertEqualToResult (pow2 40) (1099511627776))
            !(assertEqualToResult (match &self (val _x) (+ _x 1)) (5000000001))
            !(assertEqualToResult (* 9223372036854775807 2) (-2))
            """.trimIndent()
        )
    }

    /** `/` was a float division: `(/ 7 2)` answered 3.5. */
    @Test
    fun `two integers divide as integers`() {
        run(
            "IntDivision",
            """
            (= (half _x) (/ _x 2))
            !(assertEqualToResult (/ 7 2) (3))
            !(assertEqualToResult (/ -7 2) (-3))
            !(assertEqualToResult (% -7 2) (-1))
            !(assertEqualToResult (half 7) (3))
            !(assertEqualToResult (/ 7.0 2) (3.5))
            """.trimIndent()
        )
    }

    @Test
    fun `an integer zero divisor is the reference's error term`() {
        val error = assertFailsWith<InvocationTargetException> { run("DivZero", "!(/ 1 0)") }
        assertEquals("(Error (/ 1 0) DivisionByZero)", (error.cause as MettaError).error.toString())
    }

    /** A declared `Int` stays a Java int; a literal beside it is narrowed where it fits. */
    @Test
    fun `a declared Int keeps int slots and narrows its literals`() {
        compile(
            "DeclaredInt.metta",
            """
            (: inc (-> Int Int))
            (= (inc _n) (+ _n 1))
            (: small (-> Int Int))
            (= (small _n) (if (< _n 2) 1 0))
            """.trimIndent().d()
        ).let { (result, messageCollector) ->
            assertTrue(messageCollector.list().isEmpty(), "no diagnostics expected: ${messageCollector.list()}")
            val cls = result[0].getClass()
            val inc = cls.getMethod("inc", Int::class.java)
            assertEquals(Integer.TYPE, inc.returnType)
            assertEquals(6, inc.invoke(null, 5))
            assertEquals(1, cls.getMethod("small", Int::class.java).invoke(null, 1))
        }
    }

    /** A long parameter takes two local slots: the non-reduction fallback read the wrong one. */
    @Test
    fun `a multivalued function over longs packs its arguments`() {
        run(
            "LongSlots",
            """
            (= (mycalc _x _y) (+ _x _y))
            (= (mycalc _x _y) (- _x _y))
            !(assertEqualToResult (mycalc 1 2) (3 -1))
            """.trimIndent()
        )
    }
}
