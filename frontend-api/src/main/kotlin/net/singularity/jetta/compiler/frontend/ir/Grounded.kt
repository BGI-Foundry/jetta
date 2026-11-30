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

/**
 * A hash consistent with [groundedValuesEqual]: a number hashes by its `double` value, so
 * `3`, `3L` and `3.0` share one, and both zeros hash as `0.0`.
 */
fun groundedValueHash(v: Any?): Int =
    if (isIntegral(v) || isFloating(v)) {
        val d = (v as Number).toDouble()
        if (d == 0.0) 0 else d.hashCode()
    } else v?.hashCode() ?: 0
