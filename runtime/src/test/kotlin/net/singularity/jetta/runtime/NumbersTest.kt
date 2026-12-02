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

    /** `/` and `%` of two integers of a known kind, as compiled code calls them. */
    @Test
    fun `an integer zero divisor is the reference's error term`() {
        assertEquals(3L, Numbers.quotient(7L, 2L))
        assertEquals(-1, Numbers.remainder(-7, 2))
        val error = assertFailsWith<MettaError> { Numbers.quotient(1L, 0L) }
        assertEquals("(Error (/ 1 0) DivisionByZero)", error.error.toString())
        assertFailsWith<MettaError> { Numbers.remainder(1, 0) }
    }

    /** The operators a variable head reaches, `($op a b)`, compute like compiled arithmetic. */
    @Test
    fun `grounded operators compute integers as i64`() {
        val ops = net.singularity.jetta.runtime.functions.GroundedOps
        assertEquals(Grounded(10_000_000_000L), ops.times(Grounded(100_000), Grounded(100_000)))
        assertEquals(Grounded(5_000_000_001L), ops.plus(Grounded(5_000_000_000L), Grounded(1)))
        assertEquals(Grounded(3), ops.div(Grounded(7), Grounded(2)))
        assertEquals(Grounded(1.5), ops.mod(Grounded(7.5), Grounded(2)))
        assertEquals("(Error (/ 1 0) DivisionByZero)", ops.div(Grounded(1), Grounded(0)).toString())
    }
}
