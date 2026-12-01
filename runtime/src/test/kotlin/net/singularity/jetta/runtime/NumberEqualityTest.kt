package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.runtime.functions.GroundedOps
import net.singularity.jetta.runtime.space.SpaceImpl
import net.singularity.jetta.runtime.space.atoms.SGrounded
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotEquals

/**
 * A grounded number is hyperon's one `Number`: an integer and a float are equal when their
 * values agree after promotion. Every answer is metta-repl's (tests/hyperon/h32).
 */
class NumberEqualityTest {

    @Test
    fun `integers and floats of one value are one atom`() {
        val values = listOf(Grounded(3), Grounded(3L), Grounded(3.0))
        for (a in values) for (b in values) {
            assertEquals(a, b)
            assertEquals(a.hashCode(), b.hashCode())
        }
        assertEquals(Grounded(0.0), Grounded(-0.0))
        assertEquals(Grounded(0.0).hashCode(), Grounded(-0.0).hashCode())
        assertNotEquals<Any>(Grounded(3), Grounded(3.5))
        assertNotEquals<Any>(Grounded(5), Grounded("5"))
        // Two integers compare exactly, not through a double.
        assertNotEquals(Grounded(Long.MAX_VALUE), Grounded(Long.MAX_VALUE - 1))
        // Reflexive for NaN: atoms are keys of JVM collections.
        assertEquals(Grounded(Double.NaN), Grounded(Double.NaN))
    }

    /** Equal values hash alike across kinds, also negative, at 2^53 and beyond, and at ±0. */
    @Test
    fun `equal numbers share a hash at every magnitude`() {
        val big = 1L shl 53
        val cases = listOf(
            listOf<Any>(-1, -1L, -1.0),
            listOf<Any>(Int.MIN_VALUE, Int.MIN_VALUE.toLong(), Int.MIN_VALUE.toDouble()),
            listOf<Any>(big - 1, (big - 1).toDouble()),
            listOf<Any>(big, big.toDouble()),
            // 2^53+1 is not a double: it promotes to 2^53, so the two compare equal.
            listOf<Any>(big + 1, (big + 1).toDouble()),
            listOf<Any>(Long.MAX_VALUE, Long.MAX_VALUE.toDouble()),
            listOf<Any>(0, 0L, 0.0, -0.0),
        )
        for (equal in cases) for (a in equal) for (b in equal) {
            assertEquals(Grounded(a), Grounded(b), "$a ${a.javaClass.simpleName} vs $b ${b.javaClass.simpleName}")
            assertEquals(Grounded(a).hashCode(), Grounded(b).hashCode(), "hash of $a vs $b")
        }
    }

    @Test
    fun `packed atoms compare like their grounded atoms`() {
        assertEquals<Any>(SGrounded(3), SGrounded(3.0))
        assertEquals(SGrounded(3).hashCode(), SGrounded(3L).hashCode())
    }

    @Test
    fun `a query finds a fact holding the same number in another kind`() {
        val space = SpaceImpl().apply { enablePerCallBindings = false }
        space.add(Expression(Symbol("foo"), Grounded(3)))
        space.add(Expression(Symbol("bar"), Grounded(2.0)))
        val ok = Symbol("ok")
        assertEquals(1, space.match(Expression(Symbol("foo"), Grounded(3.0)), ok).size)
        assertEquals(1, space.match(Expression(Symbol("foo"), Grounded(3L)), ok).size)
        assertEquals(1, space.match(Expression(Symbol("bar"), Grounded(2)), ok).size)
        assertEquals(0, space.match(Expression(Symbol("bar"), Grounded(2.5)), ok).size)
    }

    @Test
    fun `unique-atom keeps one of equal numbers`() {
        val xs = Expression(Grounded(1), Grounded(1.0), Grounded(2))
        assertEquals(Expression(Grounded(1), Grounded(2)), AtomSetOps.`unique-atom`(xs))
    }

    @Test
    fun `runtime comparison promotes and orders NaN nowhere`() {
        assertEquals(Symbol("True"), GroundedOps.eq(Grounded(3), Grounded(3.0)))
        assertEquals(Symbol("False"), GroundedOps.eq(Grounded(Long.MAX_VALUE), Grounded(Long.MAX_VALUE - 1)))
        assertEquals(Symbol("False"), GroundedOps.eq(Grounded(Double.NaN), Grounded(Double.NaN)))
        assertEquals(Symbol("False"), GroundedOps.gt(Grounded(Double.NaN), Grounded(1)))
        assertEquals(Symbol("True"), GroundedOps.eq(Grounded(0.0), Grounded(-0.0)))
    }
}
