package net.singularity.jetta.runtime.space.atoms

import net.singularity.jetta.compiler.frontend.ir.groundedValueHash
import net.singularity.jetta.compiler.frontend.ir.groundedValuesEqual

/** Equal like its [net.singularity.jetta.compiler.frontend.ir.Grounded]: numbers by promoted value. */
data class SGrounded<T>(var value: T) : SAtom {
    override fun equals(other: Any?): Boolean =
        this === other || (other is SGrounded<*> && groundedValuesEqual(value, other.value))

    override fun hashCode(): Int = groundedValueHash(value)
}
