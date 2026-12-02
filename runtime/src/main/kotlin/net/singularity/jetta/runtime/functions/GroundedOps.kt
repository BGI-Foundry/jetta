package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.compiler.frontend.ir.operatorName

/**
 * Grounded arithmetic/comparison/boolean operators as individual static methods, registered in
 * [JettaLinkRegistry] as MethodHandles so an operator applied through a variable head
 * (`($op a b)` with `$op` bound to `+`) is dispatched by [JettaCallSite] as one indirect
 * MethodHandle call rather than an operator switch.
 *
 * Each method unwraps its operands from their `Grounded`/`BoundAtom` envelopes to numbers and
 * returns a `Grounded` result (arithmetic) or the `True`/`False` symbol (comparison). A
 * non-numeric operand (an unreduced expression, a bare symbol) yields null — "not computable"
 * — so [JettaCallSite.dispatch] leaves the application inert instead of forcing a result.
 * Integers compute as hyperon's i64 (wrapping); a Double operand promotes the result to Double.
 */
object GroundedOps {

    @JvmStatic fun plus(a: Any?, b: Any?): Atom? = arith(a, b, { x, y -> x + y }, { x, y -> x + y })
    @JvmStatic fun minus(a: Any?, b: Any?): Atom? = arith(a, b, { x, y -> x - y }, { x, y -> x - y })
    @JvmStatic fun times(a: Any?, b: Any?): Atom? = arith(a, b, { x, y -> x * y }, { x, y -> x * y })

    /** Two integers divide as integers, truncating; a zero divisor is the reference's error term. */
    @JvmStatic fun div(a: Any?, b: Any?): Atom? = division("/", a, b, { x, y -> x / y }, { x, y -> x / y })

    /** The remainder, with the dividend's sign; over a float, fmod. */
    @JvmStatic fun mod(a: Any?, b: Any?): Atom? = division("%", a, b, { x, y -> x % y }, { x, y -> x % y })

    @JvmStatic fun lt(a: Any?, b: Any?): Atom? = compare(a, b) { c -> c < 0 }
    @JvmStatic fun gt(a: Any?, b: Any?): Atom? = compare(a, b) { c -> c > 0 }
    @JvmStatic fun le(a: Any?, b: Any?): Atom? = compare(a, b) { c -> c <= 0 }
    @JvmStatic fun ge(a: Any?, b: Any?): Atom? = compare(a, b) { c -> c >= 0 }
    @JvmStatic fun eq(a: Any?, b: Any?): Atom? = compare(a, b) { c -> c == 0 }

    // Boolean operators, e.g. `(not False)` reached through a variable head. A MeTTa boolean is a
    // `Grounded<Boolean>` or the symbol read back from data; either counts.
    @JvmStatic fun not(a: Any?): Atom? = bool(a)?.let { truth(!it) }
    @JvmStatic fun and(a: Any?, b: Any?): Atom? { val x = bool(a) ?: return null; val y = bool(b) ?: return null; return truth(x && y) }
    @JvmStatic fun or(a: Any?, b: Any?): Atom? { val x = bool(a) ?: return null; val y = bool(b) ?: return null; return truth(x || y) }

    private fun truth(b: Boolean): Atom = Symbol(if (b) "True" else "False")

    private fun bool(value: Any?): Boolean? = when (val v = value.bare()) {
        is Boolean -> v
        is Grounded<*> -> v.value as? Boolean
        is Symbol -> when (v.name) { "True" -> true; "False" -> false; else -> null }
        else -> null
    }

    private inline fun arith(
        a: Any?, b: Any?,
        longs: (Long, Long) -> Long,
        doubles: (Double, Double) -> Double,
    ): Atom? {
        val x = num(a) ?: return null
        val y = num(b) ?: return null
        return if (isDouble(x, y)) Grounded(doubles(x.toDouble(), y.toDouble()))
        else integer(longs(x.toLong(), y.toLong()))
    }

    private inline fun division(
        op: String, a: Any?, b: Any?,
        longs: (Long, Long) -> Long,
        doubles: (Double, Double) -> Double,
    ): Atom? {
        val x = num(a) ?: return null
        val y = num(b) ?: return null
        if (isDouble(x, y)) return Grounded(doubles(x.toDouble(), y.toDouble()))
        if (y.toLong() == 0L) {
            return Expression(Symbol("Error"), Expression(Symbol(op), Grounded(x), Grounded(y)), Symbol("DivisionByZero"))
        }
        return integer(longs(x.toLong(), y.toLong()))
    }

    /**
     * An integer result: hyperon's i64, wrapping. Held as an `Int` when it fits, as the literals
     * are, so data keeps one representation for small numbers; equal to the `Long` by value.
     */
    private fun integer(v: Long): Atom =
        if (v >= Int.MIN_VALUE && v <= Int.MAX_VALUE) Grounded(v.toInt()) else Grounded(v)

    private inline fun compare(a: Any?, b: Any?, test: (Int) -> Boolean): Atom? {
        val x = num(a) ?: return null
        val y = num(b) ?: return null
        // Two integers compare exactly; a float promotes both, as hyperon's Number does.
        // `compareTo` would order NaN and -0.0, so floats use the IEEE operators.
        val c = if (!isDouble(x, y)) x.toLong().compareTo(y.toLong()) else {
            val dx = x.toDouble()
            val dy = y.toDouble()
            when {
                dx < dy -> -1
                dx > dy -> 1
                dx == dy -> 0
                else -> return Symbol("False") // NaN: no ordering and not equal
            }
        }
        return Symbol(if (test(c)) "True" else "False")
    }

    private fun isDouble(a: Number, b: Number): Boolean = a is Double || b is Double || a is Float || b is Float

    private fun num(value: Any?): Number? = when (val v = value.bare()) {
        is Number -> v
        is Grounded<*> -> v.value as? Number
        else -> null
    }

    /** Operator symbol -> static method name, seeded into [JettaLinkRegistry]. */
    val OPS: Map<String, String> = mapOf(
        "+" to "plus", "-" to "minus", "*" to "times", "/" to "div", "%" to "mod",
        "<" to "lt", ">" to "gt", "<=" to "le", ">=" to "ge", "==" to "eq",
        "and" to "and", "or" to "or",
    )

    /** Unary operator symbol -> static method name, seeded like [OPS]. */
    val UNARY_OPS: Map<String, String> = mapOf("not" to "not")

    /**
     * Dispatch a binary grounded operator by its surface symbol. Returns the computed
     * `Grounded`/`True`/`False`, or null when [op] is not a grounded operator or an operand
     * is not a number ("not computable" — leave the application inert). See [applyTo].
     */
    @JvmStatic
    fun apply(op: String, a: Any?, b: Any?): Atom? = when (op) {
        "+" -> plus(a, b)
        "-" -> minus(a, b)
        "*" -> times(a, b)
        // Both the surface spellings and the canonical Predefined names reach here.
        "/", "div" -> div(a, b)
        "%", "mod" -> mod(a, b)
        "<" -> lt(a, b)
        ">" -> gt(a, b)
        "<=" -> le(a, b)
        ">=" -> ge(a, b)
        "==" -> eq(a, b)
        else -> null
    }

    /**
     * `(op a b)` computed, when [atoms] is a binary grounded operator over operands it can compute
     * over; else null. Shared by [fold] and [TypeEngine], so a template like `(- $y $x)` evaluates
     * over operands that arrive as `Grounded` numbers at run time.
     */
    fun applyTo(atoms: List<Atom>): Atom? {
        if (atoms.size != 3) return null
        val op = atoms[0].operatorName() ?: return null
        return apply(op, atoms[1], atoms[2])
    }

    /**
     * Reduce a fully-substituted grounded-operator expression to its value: nested
     * sub-expressions first (`(- 8 (/ 4 6.4))`), then the head operator. A non-operator head,
     * wrong arity, or a non-numeric operand leaves it inert, matching hyperon's "unreduced unless
     * computable" rule.
     */
    fun fold(atom: Atom): Atom {
        val inner = atom.bare()
        if (inner !is Expression || inner.atoms.isEmpty()) return atom
        // Applicative order: reduce the arguments whatever the head is — hyperon answers
        // `(ln 4)` for `(ln (+ 2 2))`.
        val reduced = inner.atoms.map { fold(it) }
        applyTo(reduced)?.let { return it }
        // Nothing computed: keep the original atom (with its BoundAtom envelope) when no
        // argument changed.
        return if (reduced == inner.atoms) atom else Expression(reduced)
    }
}
