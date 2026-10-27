package net.singularity.jetta.compiler.frontend.ir

sealed interface Atom {
    var type: Atom?
    val position: SourcePosition?
    val id: Int
}

/**
 * Adds the names of the variables in this atom to [out], in order of first occurrence. Walks
 * expressions only: a lambda's or a match's own variables are not collected.
 */
fun Atom.collectVariableNamesInto(out: MutableSet<String>) {
    when (this) {
        is Variable -> out.add(name)
        is Expression -> atoms.forEach { it.collectVariableNamesInto(out) }
        else -> {}
    }
}

/** The names of the variables in this atom, in order of first occurrence (see [collectVariableNamesInto]). */
fun Atom.variableNames(): Set<String> = LinkedHashSet<String>().also { collectVariableNamesInto(it) }
