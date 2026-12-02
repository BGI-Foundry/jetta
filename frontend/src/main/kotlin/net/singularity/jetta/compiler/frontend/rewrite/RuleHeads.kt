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
            e.atoms[1].headName()
        else null
    // Only a rule an `add-atom` stores or a `remove-atom` drops: a `(= (h …) $x)` elsewhere is a
    // QUERY — the pattern of a `match` — and `h` may well have no rule at all.
    fun walk(a: Atom) {
        if (a !is Expression) return
        if (a.headName() in SPACE_EDITS && a.atoms.size == 3) {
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

/**
 * A top-level `!(add-atom &self (= (h …) body))` whose rule is written literally is the declaration
 * `(= (h …) body)` at the same place: ordered top-level semantics makes both visible from that point
 * on, to `match &self` and to calls alike. Rewritten so, `h` compiles like any declared function
 * instead of being reduced by the runtime on every call (corpus `fibadd`: fib 30 in 5 s).
 *
 * Only for a head no other `add-atom`/`remove-atom` touches, and only when every space edit in the
 * file names its rule literally — one adding `$r` could add a rule for any head. And only when no
 * run ABOVE the add can reach the head: such a run must see the call inert, which a compiled
 * function typed by its body (`fib : Int -> Int`) cannot answer. Reach is by symbol mention, through
 * the bodies of the file's rules, so a run that merely names the head counts. The run becomes `!()`,
 * so the runs keep their count and the last one its result.
 */
internal fun declareLiteralRuleAdds(code: List<Atom>, isReducibleName: (String) -> Boolean): List<Atom> {
    fun literalAdd(form: Atom): String? {
        val e = (form as? Run)?.expression ?: return null
        if (e.headName() != "add-atom" || e.atoms.size != 3) return null
        if ((e.atoms[1] as? Symbol)?.name != Predefined.SELF) return null
        val rule = e.atoms[2] as? Expression ?: return null
        if ((rule.atoms.firstOrNull() as? Special)?.value != Predefined.PATTERN || rule.atoms.size != 3) return null
        return rule.atoms[1].headName()?.takeUnless(isReducibleName)
    }
    // The head of every OTHER space edit; null for one whose atom is not a literal expression.
    val otherEdits = mutableListOf<String?>()
    fun walk(a: Atom) {
        if (a !is Expression) return
        if (a.headName() in SPACE_EDITS) {
            val atom = a.atoms.getOrNull(2) as? Expression
            otherEdits += if (atom == null) null
            else if ((atom.atoms.firstOrNull() as? Special)?.value == Predefined.PATTERN) atom.atoms.getOrNull(1).headName() ?: ""
            else "" // a plain fact: no rule for any head
        }
        a.atoms.forEach { walk(it) }
    }
    code.forEach { form ->
        if (literalAdd(form) == null) when (form) {
            is Expression -> walk(form)
            is Run -> walk(form.expression)
            else -> {}
        }
    }
    if (null in otherEdits) return code
    val touched = otherEdits.toSet()

    // Head -> the symbols its rule bodies mention, for the reach of a run.
    val mentions = mutableMapOf<String, MutableSet<String>>()
    fun ruleOf(form: Atom): Expression? = when (form) {
        is Expression -> form
        is Run -> if (literalAdd(form) != null) form.expression.atoms[2] as Expression else null
        else -> null
    }?.takeIf { (it.atoms.firstOrNull() as? Special)?.value == Predefined.PATTERN && it.atoms.size == 3 }
    code.forEach { form ->
        val rule = ruleOf(form) ?: return@forEach
        val head = rule.atoms[1].headName() ?: return@forEach
        mentions.getOrPut(head) { mutableSetOf() }.addAll(rule.atoms[2].symbolNames())
    }
    val reachedByEarlierRuns = mutableSetOf<String>()
    fun reach(name: String) {
        if (reachedByEarlierRuns.add(name)) mentions[name]?.forEach(::reach)
    }

    return code.flatMap { form ->
        val head = literalAdd(form)
        if (head == null) {
            if (form is Run) form.expression.symbolNames().forEach(::reach)
            listOf(form)
        } else if (head in touched || head in reachedByEarlierRuns) {
            (form as Run).expression.symbolNames().forEach(::reach)
            listOf(form)
        } else {
            val run = form as Run
            listOf(run.expression.atoms[2], Run(Expression(emptyList(), position = run.position)))
        }
    }
}

/** Every symbol name in [this], data positions included. */
private fun Atom.symbolNames(): Set<String> {
    val names = mutableSetOf<String>()
    fun walk(a: Atom) {
        when (a) {
            is Symbol -> names += a.name
            is Expression -> a.atoms.forEach(::walk)
            else -> {}
        }
    }
    walk(this)
    return names
}
