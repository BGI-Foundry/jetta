package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * The heads a file defines by a top-level `=` rule ([declared]) and those whose rules an
 * `add-atom` stores or a `remove-atom` drops ([dynamic]) — see `FunctionRewriter.dynamicHeads`.
 */
internal class RuleHeads(val declared: Set<String>, val dynamic: Set<String>)

/** Collects [RuleHeads] from a file's top-level forms; a head [isReducibleName] owns is never dynamic. */
internal fun ruleHeads(code: List<Atom>, isReducibleName: (String) -> Boolean): RuleHeads {
    val declared = mutableSetOf<String>()
    val nested = mutableSetOf<String>()
    fun ruleHead(e: Expression): String? =
        if ((e.atoms.firstOrNull() as? Special)?.value == Predefined.PATTERN && e.atoms.size == 3)
            ((e.atoms[1] as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name
        else null
    // Only a rule an `add-atom` stores or a `remove-atom` drops: a `(= (h …) $x)` elsewhere is a
    // QUERY — the pattern of a `match` — and `h` may well have no rule at all.
    fun walk(a: Atom) {
        if (a !is Expression) return
        if ((a.atoms.firstOrNull() as? Symbol)?.name in SPACE_EDITS && a.atoms.size == 3) {
            (a.atoms[2] as? Expression)?.let { e -> ruleHead(e)?.let { nested += it } }
        }
        a.atoms.forEach { walk(it) }
    }
    code.forEach { form ->
        when (form) {
            is Expression -> {
                val head = ruleHead(form)
                if (head != null) { declared += head; walk(form.atoms[2]) } else walk(form)
            }
            is Run -> walk(form.expression)
            else -> {}
        }
    }
    // A head this file also defines is included: `(= (color) red)` then
    // `!(add-atom &self (= (color) blue))` makes `(color)` answer both.
    return RuleHeads(declared, nested.filterTo(mutableSetOf()) { !isReducibleName(it) })
}

private val SPACE_EDITS = setOf("add-atom", "remove-atom")
