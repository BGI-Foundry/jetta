package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * The static call sites of a module's untyped functions, and which of them escape.
 *
 * An untyped function's numeric parameter is no kind the body can tell: `(= (inc $x) (+ $x 1))`
 * says only "a number". Its kind is the join of what its callers pass ([joinNumericKinds]). That is
 * sound only when every caller is known: a function whose name occurs other than as the head of
 * a static call — as data, a template, a variable head's value, an argument to `add-atom`, a fact
 * in the space — can be applied to anything at run time, so it [escapes] and takes `Number`.
 */
internal class CallSiteCensus(private val functions: Map<String, FunctionDefinition>) {
    /** Per function, each static call: the calling function, and the argument types. */
    val calls = mutableMapOf<String, MutableList<Pair<String, List<Atom?>>>>()
    val escapes = mutableSetOf<String>()

    /** Scan the body of the function [caller]. */
    fun scanCode(atom: Atom, caller: String) {
        when (atom) {
            is Expression -> {
                val f = (atom.atoms.firstOrNull() as? Symbol)?.name?.let { functions[it] }
                if (f != null && atom.resolved != null && atom.arguments().size == f.params.size) {
                    calls.getOrPut(f.name) { mutableListOf() }.add(caller to atom.arguments().map { it.type })
                    atom.arguments().forEach { scanCode(it, caller) }
                } else {
                    atom.atoms.forEach { scanCode(it, caller) }
                }
            }
            is Symbol -> if (atom.name in functions) escapes += atom.name
            is Match -> atom.branches.forEach { branch ->
                branch.cond?.let { scanCode(it, caller) }
                scanCode(branch.body, caller)
            }
            is Lambda -> scanCode(atom.body, caller)
            else -> {}
        }
    }

    /**
     * A space fact naming a function lets the running program apply it to anything: escaping.
     * The function's own `=` rules and its `:`/`@` facts are not uses.
     */
    fun scanSpaceAtom(atom: Expression) {
        val head = atom.atoms.firstOrNull()
        val subject = atom.atoms.getOrNull(1)
        when (head.operatorName()) {
            Predefined.PATTERN -> if (((subject as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name in functions) return
            Predefined.TYPE, Predefined.ANNOTATION -> if ((subject as? Symbol)?.name in functions) return
        }
        mentions(atom)
    }

    private fun mentions(atom: Atom) {
        when (atom) {
            is Symbol -> if (atom.name in functions) escapes += atom.name
            is Expression -> atom.atoms.forEach(::mentions)
            else -> {}
        }
    }
}

/** A numeric argument's kind; anything else (an atom, an unknown kind) is a `Number`. */
internal fun numericKindOf(type: Atom?): Atom = when (type) {
    GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE -> type
    else -> GroundedType.NUMBER
}

/** The join in `Int ⊑ Long ⊑ Number`, `Double ⊑ Number`. */
internal fun joinNumericKinds(a: Atom, b: Atom): Atom = when {
    a == b -> a
    a in INTEGRAL && b in INTEGRAL -> GroundedType.LONG
    else -> GroundedType.NUMBER
}

private val INTEGRAL = setOf<Atom>(GroundedType.INT, GroundedType.LONG)

internal fun Atom?.isNumberKind(): Boolean =
    this == GroundedType.INT || this == GroundedType.LONG || this == GroundedType.DOUBLE || this == GroundedType.NUMBER
