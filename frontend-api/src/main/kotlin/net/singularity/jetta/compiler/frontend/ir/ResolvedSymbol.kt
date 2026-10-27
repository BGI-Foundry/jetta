package net.singularity.jetta.compiler.frontend.ir

import net.singularity.jetta.compiler.frontend.resolve.JvmMethod

/**
 * What a call site's head resolved to.
 *
 * [alternatives] is non-empty only for a name that more than one visible module defines. The
 * reference unions the answers of all such rules, so codegen invokes [jvmMethod] and every
 * alternative and collects one bag; [isMultiValued] is then true. See `Context.resolveUserFunction`.
 */
data class ResolvedSymbol(
    val jvmMethod: JvmMethod,
    val arrowType: ArrowType?,
    val isMultiValued: Boolean,
    val alternatives: List<JvmMethod> = emptyList(),
)
