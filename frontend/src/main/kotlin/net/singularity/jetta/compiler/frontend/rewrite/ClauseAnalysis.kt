package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Whole-program set of function names ever called RELATIONALLY — some call site passes an
 * argument carrying a free (unbound) variable. Such a call needs the space-unification
 * fallback (`JettaCallSite.reduceOrInert`), which only the multivalued Match emits, so a
 * relational callee must not become scalar dispatch.
 *
 * Over-approximates toward relational, the safe direction: the bound set at a call site is
 * just the enclosing clause's pattern variables (plus `let` bindings; runs bind nothing), and
 * any free variable anywhere inside an argument counts.
 */
internal fun relationalCallees(clauses: Map<String, List<Pair<Expression, Atom>>>, runs: List<Atom>): Set<String> {
    val relational = mutableSetOf<String>()

    fun walk(atom: Atom, bound: Set<String>) {
        if (atom !is Expression) return
        val head = atom.atoms.firstOrNull()
        // `let`/`let*` variables are bound in the body, so `(render $e)` in
        // `(let $e (gen $d) … (render $e) …)` is not relational. Runs before LetRewriter,
        // so `let`/`let*` are still literal here.
        if (head is Symbol && head.name == "let" && atom.atoms.size == 4) {
            walk(atom.atoms[2], bound)
            walk(atom.atoms[3], bound + atom.atoms[1].variableNames())
            return
        }
        if (head is Symbol && head.name == "let*" && atom.atoms.size == 3) {
            var b = bound
            (atom.atoms[1] as? Expression)?.atoms?.forEach { pair ->
                if (pair is Expression && pair.atoms.size == 2) {
                    walk(pair.atoms[1], b)
                    b = b + pair.atoms[0].variableNames()
                }
            }
            walk(atom.atoms[2], b)
            return
        }
        (head as? Symbol)?.let { h ->
            val argsHaveFreeVar = atom.atoms.drop(1).any { arg ->
                arg.variableNames().any { it !in bound }
            }
            if (argsHaveFreeVar) relational.add(h.name)
        }
        atom.atoms.forEach { walk(it, bound) }
    }

    // Interprocedural fixpoint: once F is relational, all of F's parameters may be free, so
    // F's body is walked with nothing bound — `(green $x)` → frog → `(croaks $x)` makes
    // each callee relational in turn. Monotone, so it terminates.
    do {
        val before = relational.size
        clauses.forEach { (name, list) ->
            list.forEach { (pattern, value) ->
                val bound =
                    if (name in relational) emptySet() else pattern.variableNames()
                walk(value, bound)
            }
        }
        runs.forEach { walk(it, emptySet()) }
    } while (relational.size > before)
    return relational
}

/**
 * True when the function's declared return type is a grounded VALUE (Int/Double/Bool/
 * Long/String). Untyped or symbolic returns keep the multivalued default. The value-type
 * set is inlined to avoid a backend dependency.
 */
internal fun returnsGroundedValue(arrowType: ArrowType?): Boolean =
    when (arrowType?.types?.lastOrNull()) {
        GroundedType.INT, GroundedType.DOUBLE, GroundedType.BOOLEAN,
        GroundedType.LONG, GroundedType.STRING -> true
        else -> false
    }

/**
 * True when the clause heads are provably pairwise disjoint — no input can match
 * two of them, so the merged Match yields at most one result. Sound but conservative:
 * it only reports exclusivity on a *concrete* discriminant difference (distinct head
 * symbol / literal / constructor tag at some argument position); anything it cannot
 * prove disjoint (a variable/wildcard position, same-constructor patterns differing
 * only deeper) is treated as possibly-overlapping, keeping the safe multivalued
 * default. Single-clause functions are trivially exclusive.
 */
internal fun clausesAreMutuallyExclusive(heads: List<Expression>): Boolean {
    if (heads.size <= 1) return true
    for (i in heads.indices) {
        for (j in i + 1 until heads.size) {
            if (!clausesDisjoint(heads[i], heads[j])) return false
        }
    }
    return true
}

private fun clausesDisjoint(a: Expression, b: Expression): Boolean {
    val aArgs = a.atoms.drop(1)
    val bArgs = b.atoms.drop(1)
    if (aArgs.size != bArgs.size) return true // different arity → cannot both match
    // Disjoint iff some argument position carries two concrete, differing
    // discriminants. A wildcard (variable) position never establishes disjointness.
    return aArgs.indices.any { k ->
        val da = discriminant(aArgs[k])
        val db = discriminant(bArgs[k])
        da != null && db != null && da != db
    }
}

/**
 * The concrete shape a pattern position matches on, or null for a wildcard (a
 * variable, which matches anything). Two positions with differing non-null
 * discriminants can never both match the same value; data-class equality gives a
 * sound, collision-free comparison.
 */
private sealed interface Discriminant {
    data class Sym(val name: String) : Discriminant
    data class Lit(val value: Any?) : Discriminant
    data class Ctor(val head: String, val arity: Int) : Discriminant
}

private fun discriminant(atom: Atom): Discriminant? = when (atom) {
    is Variable -> null
    is Symbol -> Discriminant.Sym(atom.name)
    is Grounded<*> -> Discriminant.Lit(atom.value)
    is Expression -> (atom.atoms.firstOrNull() as? Symbol)?.let { Discriminant.Ctor(it.name, atom.atoms.size) }
    else -> null
}
