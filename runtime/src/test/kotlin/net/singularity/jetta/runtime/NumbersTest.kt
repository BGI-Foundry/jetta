package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/** Arithmetic over a `Number` of unknown kind, as metta-repl answers it (tests/hyperon/h33). */
class NumbersTest {

    @Test
    fun `integers stay 64-bit integers and a float promotes`() {
        assertEquals(10_000_000_000L, Numbers.times(100_000, 100_000))
        assertEquals(-2L, Numbers.times(Long.MAX_VALUE, 2)) // wraps like i64
        assertEquals(2.5, Numbers.plus(1.5, 1))
        assertEquals(1.4, Numbers.plus(Grounded(0.4), Grounded(1)))
    }

    @Test
    fun `two integers divide as integers`() {
        assertEquals(3L, Numbers.divide(7, 2))
        assertEquals(-3L, Numbers.divide(-7, 2))
        assertEquals(3.5, Numbers.divide(7.0, 2))
        assertEquals(-1L, Numbers.mod(-7, 2))
        assertEquals(1.5, Numbers.mod(7.5, 2))
    }

    @Test
    fun `an integer zero divisor is an error term and a float one is infinity`() {
        val error = Expression(
            Symbol("Error"), Expression(Special("/"), Grounded(1), Grounded(0)), Symbol("DivisionByZero")
        )
        assertEquals(error, Numbers.divide(1, 0))
        assertEquals(Double.POSITIVE_INFINITY, Numbers.divide(1.0, 0))
    }

    @Test
    fun `a non-number leaves the arithmetic inert`() {
        assertEquals(Expression(Special("+"), Symbol("foo"), Grounded(1)), Numbers.plus(Symbol("foo"), 1))
    }

    @Test
    fun `orderings promote and NaN is unordered`() {
        assertTrue(Numbers.gt(1.5, 1))
        assertTrue(Numbers.le(2, 2.0))
        assertFalse(Numbers.gt(Double.NaN, 1))
        assertFalse(Numbers.le(Double.NaN, 1))
        assertTrue(Numbers.eq(3, Grounded(3.0)))
        assertFalse(Numbers.eq(Long.MAX_VALUE, Long.MAX_VALUE - 1))
        assertFailsWith<MettaError> { Numbers.gt(Symbol("foo"), 0) }
    }
}
