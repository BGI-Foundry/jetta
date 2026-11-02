package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.FunctionLike

/**
 * The types known for the variables of one function or lambda body, chained to the enclosing
 * scope. A parameter starts at its declared type, or unknown (`null`) for an untyped function.
 */
internal data class Scope(
    val functionDefinition: FunctionLike,
    val parent: Scope? = null
) {
    val isProvided = functionDefinition.arrowType != null
    val data = mutableMapOf<String, Atom?>()

    init {
        val arrowType = functionDefinition.arrowType
        if (arrowType != null) {
            data.putAll(functionDefinition.params.map { it.name }
                .zip(arrowType.types.dropLast(1)).toMap())
        } else {
            functionDefinition.params.forEach {
                data[it.name] = null
            }
        }
    }

    fun join(child: FunctionLike): Scope = Scope(child, parent = this)

    operator fun get(variableName: String): Pair<FunctionLike, Atom?>? {
        if (data.containsKey(variableName)) return functionDefinition to data[variableName]
        if (parent == null) return null
        return parent[variableName]
    }
}
