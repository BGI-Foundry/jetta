package net.singularity.jetta.compiler.frontend.ir

class Grounded<T>(val value: T, override val position: SourcePosition? = null) : Atom {
    override var type: Atom? =
        when (value) {
            is Int -> GroundedType.INT
            is Long -> GroundedType.LONG
            is Boolean -> GroundedType.BOOLEAN
            is Double -> GroundedType.DOUBLE
            is String -> GroundedType.STRING
            // Any other object (e.g. a runtime state cell) is an opaque grounded value carried
            // as a plain reference.
            else -> GroundedType.ATOM
        }

    override val id: Int = UniqueAtomIdGenerator.generate()

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is Grounded<*>) return false
        return groundedValuesEqual(value, other.value)
    }

    override fun hashCode(): Int = groundedValueHash(value)

    // A grounded Bool renders as MeTTa's True/False, as in hyperon.
    override fun toString(): String = when (value) {
        is Boolean -> if (value) "True" else "False"
        else -> value.toString()
    }
}

private fun isIntegral(v: Any?): Boolean = v is Int || v is Long || v is Short || v is Byte
private fun isFloating(v: Any?): Boolean = v is Double || v is Float

/**
 * Equality of two grounded values. Numbers are hyperon's one `Number`: an integer and a float
 * are equal when their values agree after promotion (`3`, `3L` and `3.0` are one value; `0.0`
 * is `-0.0`). Integers compare exactly as `long`s.
 *
 * One divergence: NaN equals NaN here (the reference's `f64` answers false). Atoms are keys of
 * JVM collections — the space store, indices, memo tables — and those need a reflexive equals.
 * A primitive `==` the compiler emits still answers false for NaN.
 */
fun groundedValuesEqual(a: Any?, b: Any?): Boolean {
    if (a is Int && b is Int) return a == b // the common case, first
    if (a is Number && b is Number) {
        if (isIntegral(a) && isIntegral(b)) return a.toLong() == b.toLong()
        if ((isIntegral(a) || isFloating(a)) && (isIntegral(b) || isFloating(b))) {
            val x = a.toDouble()
            val y = b.toDouble()
            return x == y || (x.isNaN() && y.isNaN())
        }
    }
    return a == b
}

/** Below this magnitude every integer is exactly a double, so an integral value has one hash. */
private const val EXACT_IN_DOUBLE = 1L shl 53

/**
 * A hash consistent with [groundedValuesEqual], so `3`, `3L` and `3.0` share one. An integral
 * value below 2^53 hashes as its `long` (cheap for an `Int`, the hot case in the indices);
 * anything else as its `double`, which is what such values are compared by. Both zeros are the
 * long 0.
 */
fun groundedValueHash(v: Any?): Int = when {
    v is Int -> v.toLong().hashCode() // the long's hash, which is `Integer.hashCode` for v >= 0
    isIntegral(v) -> {
        val l = (v as Number).toLong()
        if (l > -EXACT_IN_DOUBLE && l < EXACT_IN_DOUBLE) l.hashCode() else l.toDouble().hashCode()
    }
    isFloating(v) -> {
        val d = (v as Number).toDouble()
        if (d > -EXACT_IN_DOUBLE && d < EXACT_IN_DOUBLE && d == Math.rint(d)) d.toLong().hashCode()
        else d.hashCode()
    }
    else -> v?.hashCode() ?: 0
}
