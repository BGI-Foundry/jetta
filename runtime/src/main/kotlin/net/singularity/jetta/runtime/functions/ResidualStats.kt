package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.atomic.LongAdder

/**
 * What reached the runtime evaluator instead of compiled code: the residue partial evaluation
 * left. Off unless `-Djetta.residualStats=true`; then every entry point counts its calls by
 * head and by what that head is, and the table is printed to stderr at exit.
 *
 * The kind says how much was left to decide at run time: `linked` (a compiled function of that
 * arity — a call the compiler could have linked statically had it known the head), `builtin`,
 * `rules-or-data` (space rules answer, or nothing does: a constructor), `lambda`, and
 * `computed` (the head is itself a term: a variable, an expression).
 */
internal object ResidualStats {
    @JvmField
    val enabled: Boolean = java.lang.Boolean.getBoolean("jetta.residualStats")

    private val counts = ConcurrentHashMap<String, LongAdder>()

    init {
        if (enabled) Runtime.getRuntime().addShutdownHook(Thread(::report))
    }

    /** Count one call of [entry] on the term [term], or on the application of [head] to [arity] arguments. */
    fun hit(entry: String, term: Any?) {
        val atoms = (term.bare() as? Expression)?.atoms
        hit(entry, atoms?.firstOrNull(), (atoms?.size ?: 1) - 1)
    }

    fun hit(entry: String, head: Any?, arity: Int) {
        val h = head.bare()
        val name = when (h) {
            is Symbol -> h.name
            is Special -> h.value
            is Expression -> "(…)"
            is JettaFunction -> "λ"
            null -> "-"
            else -> h.javaClass.simpleName
        }
        counts.computeIfAbsent("$entry\t${kindOf(h, name, arity)}\t$name/$arity") { LongAdder() }.increment()
    }

    private fun kindOf(head: Any?, name: String, arity: Int): String = when {
        head is JettaFunction -> "lambda"
        head is Atom && head !is Symbol && head !is Special -> "computed"
        JettaLinkRegistry.lookup(name)?.takeIf { it.paramTypes.size == arity } != null -> "linked"
        BuiltinLinks.lookup(name) != null -> "builtin"
        else -> "rules-or-data"
    }

    private fun report() {
        val rows = counts.entries.map { it.key to it.value.sum() }.sortedByDescending { it.second }
        System.err.println("== residual calls: ${rows.sumOf { it.second }} (entry, kind, head/arity)")
        rows.forEach { (key, n) -> System.err.println("%10d\t%s".format(n, key)) }
    }
}
