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
        return value == other.value
    }

    override fun hashCode(): Int = value.hashCode()

    // A grounded Bool renders as MeTTa's True/False, as in hyperon.
    override fun toString(): String = when (value) {
        is Boolean -> if (value) "True" else "False"
        else -> value.toString()
    }
}
