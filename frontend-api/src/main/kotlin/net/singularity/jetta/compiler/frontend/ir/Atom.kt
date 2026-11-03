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

/**
 * Whether [predicate] holds for this atom or for an atom inside it. Walks expressions only, like
 * [collectVariableNamesInto]: a lambda's body or a match's branches are not entered.
 */
fun Atom.anyInExpressions(predicate: (Atom) -> Boolean): Boolean =
    predicate(this) || this is Expression && atoms.any { it.anyInExpressions(predicate) }

/** Whether this atom mentions a variable (see [anyInExpressions]). */
fun Atom.hasVariable(): Boolean = anyInExpressions { it is Variable }

/** The name of this expression's head when that head is a [Symbol]; null for any other atom. */
fun Atom?.headName(): String? = ((this as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name
