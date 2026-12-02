package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare

/**
 * Arithmetic and comparisons over a value of static type `Number` whose kind the compiler does
 * not know: hyperon's `Number`, an `Integer(i64)` or a `Float(f64)` decided by the value.
 *
 * Such a value travels as an `Object` (see `GroundedType.NUMBER`): a raw `java.lang.Number`, or
 * an atom — a `Grounded` number, or a non-number a `Number` parameter accepted, like the untyped
 * symbol in `(inc foo)`. Integers compute as 64-bit longs and wrap like i64; a float operand
 * promotes both to double. A non-number operand leaves the operation inert: `(+ foo 1)`.
 */
object Numbers {

    @JvmStatic fun plus(a: Any?, b: Any?): Any = arith(Predefined.PLUS, a, b, { x, y -> x + y }, { x, y -> x + y })
    @JvmStatic fun minus(a: Any?, b: Any?): Any = arith(Predefined.MINUS, a, b, { x, y -> x - y }, { x, y -> x - y })
    @JvmStatic fun times(a: Any?, b: Any?): Any = arith(Predefined.TIMES, a, b, { x, y -> x * y }, { x, y -> x * y })

    /** Two integers divide as integers, truncating; an integer zero divisor is an error term. */
    @JvmStatic fun divide(a: Any?, b: Any?): Any = integerOrFloat(Predefined.DIVIDE, a, b, { x, y -> x / y }, { x, y -> x / y })

    /** Remainder with the dividend's sign; on floats, fmod. */
    @JvmStatic fun mod(a: Any?, b: Any?): Any = integerOrFloat(Predefined.MOD, a, b, { x, y -> x % y }, { x, y -> x % y })

    /**
     * `/` and `%` of two integers of a known kind, as compiled code calls them: truncating, with the
     * dividend's sign. A zero divisor ends the evaluation with the reference's error term — a
     * primitive result has no room for the `(Error …)` atom.
     */
    @JvmStatic fun quotient(a: Long, b: Long): Long = if (b == 0L) throw zero(Predefined.DIVIDE, a, b) else a / b
    @JvmStatic fun remainder(a: Long, b: Long): Long = if (b == 0L) throw zero(Predefined.MOD, a, b) else a % b
    @JvmStatic fun quotient(a: Int, b: Int): Int = if (b == 0) throw zero(Predefined.DIVIDE, a, b) else a / b
    @JvmStatic fun remainder(a: Int, b: Int): Int = if (b == 0) throw zero(Predefined.MOD, a, b) else a % b

    private fun zero(op: String, a: Any, b: Any): MettaError = MettaError(divisionByZero(op, a, b))

    @JvmStatic fun lt(a: Any?, b: Any?): Boolean = order(Predefined.COND_LT, a, b) { it < 0 }
    @JvmStatic fun gt(a: Any?, b: Any?): Boolean = order(Predefined.COND_GT, a, b) { it > 0 }
    @JvmStatic fun le(a: Any?, b: Any?): Boolean = order(Predefined.COND_LE, a, b) { it <= 0 }
    @JvmStatic fun ge(a: Any?, b: Any?): Boolean = order(Predefined.COND_GE, a, b) { it >= 0 }

    /** Equal by promoted value; a non-number compares structurally, as the atoms. */
    @JvmStatic fun eq(a: Any?, b: Any?): Boolean {
        val x = number(a)
        val y = number(b)
        if (x == null || y == null) return asAtom(a) == asAtom(b)
        return if (isFloat(x) || isFloat(y)) x.toDouble() == y.toDouble() else x.toLong() == y.toLong()
    }

    /** The atom form of a `Number` value: a raw number is wrapped in `Grounded`. */
    @JvmStatic fun asAtom(value: Any?): Atom = JettaProgram.asQuotedAtom(value)

    /** The number under a `Number` value's envelopes, or null for a non-number. */
    @JvmStatic fun number(value: Any?): Number? = when (val v = value.bare()) {
        is Number -> v
        is Grounded<*> -> v.value as? Number
        else -> null
    }

    private fun isFloat(n: Number): Boolean = n is Double || n is Float

    private inline fun arith(
        op: String, a: Any?, b: Any?,
        longs: (Long, Long) -> Long,
        doubles: (Double, Double) -> Double,
    ): Any {
        val x = number(a) ?: return inert(op, a, b)
        val y = number(b) ?: return inert(op, a, b)
        return if (isFloat(x) || isFloat(y)) doubles(x.toDouble(), y.toDouble())
        else longs(x.toLong(), y.toLong())
    }

    private inline fun integerOrFloat(
        op: String, a: Any?, b: Any?,
        longs: (Long, Long) -> Long,
        doubles: (Double, Double) -> Double,
    ): Any {
        val x = number(a) ?: return inert(op, a, b)
        val y = number(b) ?: return inert(op, a, b)
        if (isFloat(x) || isFloat(y)) return doubles(x.toDouble(), y.toDouble())
        val divisor = y.toLong()
        if (divisor == 0L) return divisionByZero(op, a, b)
        return longs(x.toLong(), divisor)
    }

    /**
     * An ordering. NaN is unordered (every ordering is false). A non-number cannot be ordered: the
     * reference leaves the comparison — and the `if` over it — inert, which a compiled boolean
     * cannot express yet, so it is an error term.
     */
    private inline fun order(op: String, a: Any?, b: Any?, test: (Int) -> Boolean): Boolean {
        val x = number(a)
        val y = number(b)
        if (x == null || y == null) throw MettaError(Expression(Symbol(Errors.ERROR), inert(op, a, b), Symbol("NotComparable")))
        if (!isFloat(x) && !isFloat(y)) return test(x.toLong().compareTo(y.toLong()))
        val dx = x.toDouble()
        val dy = y.toDouble()
        return when {
            dx < dy -> test(-1)
            dx > dy -> test(1)
            dx == dy -> test(0)
            else -> false
        }
    }

    private fun inert(op: String, a: Any?, b: Any?): Expression = Expression(Special(op), asAtom(a), asAtom(b))

    private fun divisionByZero(op: String, a: Any?, b: Any?): Expression =
        Expression(Symbol(Errors.ERROR), inert(op, a, b), Symbol("DivisionByZero"))
}
