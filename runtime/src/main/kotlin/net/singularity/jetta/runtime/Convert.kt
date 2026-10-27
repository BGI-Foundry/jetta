package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol

/**
 * Runtime support for MeTTa's non-determinism primitives `superpose` and `collapse`
 * (hyperon stdlib). They convert between a tuple and a non-deterministic bag of results,
 * which JeTTa represents as a [List] of [Atom]s.
 */
object Convert {
    /**
     * Strip a value out of its MeTTa envelope, if it has one.
     *
     * An `Object`-typed slot (declared `Any` or `Number`) may hold either a `Grounded` (a value
     * that travelled as data) or a bare box (a computed primitive); reading it as a primitive
     * goes through here instead of casting to `Grounded`.
     */
    @JvmStatic
    fun unwrapValue(value: Any?): Any? = when (value) {
        is BoundAtom -> unwrapValue(value.atom)
        is net.singularity.jetta.compiler.frontend.ir.Grounded<*> -> value.value
        else -> value
    }

    /**
     * `superpose` — turn a tuple into a nondeterministic result.
     * `(superpose (a b c))` yields the alternatives `a`, `b`, `c`; `(superpose ())`
     * yields no results. The argument is an [Expression] whose children become the
     * branches; a non-expression argument is returned as a single branch.
     */
    @JvmStatic
    fun superpose(tuple: Atom): List<Atom> =
        when (val t = if (tuple is BoundAtom) tuple.atom else tuple) {
            is Expression -> t.atoms
            else -> listOf(t)
        }

    /** `superpose` over an evaluated argument — see `FunctionRewriter.unionSuperpose`. */
    @JvmStatic
    fun __superpose(tuple: Atom): List<Atom> = superpose(tuple)

    /**
     * `empty` — the empty non-deterministic result: zero branches, so it prunes the branch it
     * appears in, as in `(if (> $d 0) … (empty))`. Equivalent to `(superpose ())`.
     */
    @JvmStatic
    fun empty(): List<Atom> = emptyList()

    /**
     * `__unquote` — strip one `quote` layer: `(quote X) → X`, anything else unchanged. The
     * runtime half of a pattern-`let` `(let (quote $v) VAL BODY)`, which LetRewriter lowers to
     * `(let $v (__unquote VAL) BODY)`. The user-level `unquote` is the library's rule.
     */
    @JvmStatic
    fun __unquote(value: Any?): Atom {
        val a = (if (value is BoundAtom) value.atom else value) as Atom
        return if (a is Expression && a.atoms.size == 2 && isQuoteHead(a.atoms[0])) a.atoms[1] else a
    }

    private fun isQuoteHead(head: Atom): Boolean =
        (head as? Symbol)?.name == "quote" || (head as? Special)?.value == "quote"

    /**
     * `unique` — a non-determinism barrier that drops duplicate results (structural equality),
     * keeping first-seen order. The argument arrives as a [List] when multivalued, else bare.
     */
    @JvmStatic
    fun unique(value: Any?): List<Atom> {
        val bag = when (value) {
            null -> return emptyList()
            is List<*> -> value
            else -> listOf(value)
        }
        val distinct = LinkedHashSet<Atom>()
        bag.forEach {
            when (val x = if (it is BoundAtom) it.atom else it) {
                is Atom -> distinct.add(x)
                else -> distinct.add(Grounded(x))
            }
        }
        return distinct.toList()
    }

    /**
     * `collapse` — convert a nondeterministic result into a tuple.
     * It is a non-determinism barrier: the argument is evaluated and all of its results
     * are collected into a single [Expression]. A multivalued argument arrives as a
     * [List]; a single-valued one arrives as a bare [Atom]. Empty results collapse to
     * the empty tuple `()`; `(collapse (shape))` with no rule for `shape` yields
     * `((shape))`.
     */
    @JvmStatic
    fun collapse(value: Any?): Atom {
        // A scalar call's value may arrive unwrapped, e.g. a boxed `Integer` from an `Int` function.
        fun unwrap(a: Any?): Atom = when (val x = if (a is BoundAtom) a.atom else a) {
            is Atom -> x
            else -> Grounded(x)
        }
        return when (value) {
            null -> Expression(emptyList())
            is List<*> -> Expression(value.map { unwrap(it) })
            else -> Expression(listOf(unwrap(value)))
        }
    }

    /**
     * `once` — a non-determinism barrier that keeps only the FIRST result of its argument.
     * The multivalued argument arrives as the full [List] (like `collapse`); `once` returns
     * its first element (unwrapping the per-branch [BoundAtom] to the substituted value), or
     * the unit atom `()` when there are no results. Used to make a query deterministic, e.g.
     * `(once (match &self …))`.
     */
    @JvmStatic
    fun once(value: Any?): Atom {
        val first = when (value) {
            is List<*> -> value.firstOrNull()
            else -> value
        } ?: return Expression(emptyList())
        return (if (first is BoundAtom) first.atom else first) as Atom
    }

    /**
     * `msort` — sort a tuple's elements into a canonical order ([compareAtoms]), typically
     * `(msort (collapse …))` to make a result bag comparable to a literal. A non-Expression
     * argument is returned unchanged.
     */
    @JvmStatic
    fun msort(value: Any?): Atom {
        val atom = when (value) {
            is BoundAtom -> value.atom
            is Atom -> value
            is List<*> -> Expression(value.map { (if (it is BoundAtom) it.atom else it) as Atom })
            else -> return Expression(emptyList())
        }
        return when (atom) {
            is Expression -> Expression(atom.atoms.sortedWith(::compareAtoms))
            else -> atom
        }
    }

    /**
     * Canonical structural order over atoms, matching hyperon's `msort`. Expressions compare
     * element-wise, a shorter prefix first (`(wu)` before `(wu 42)`); leaves compare by text
     * and sort before expressions.
     */
    private fun compareAtoms(a: Atom, b: Atom): Int = when {
        a is Expression && b is Expression -> {
            val n = minOf(a.atoms.size, b.atoms.size)
            var i = 0
            var c = 0
            while (i < n && c == 0) { c = compareAtoms(a.atoms[i], b.atoms[i]); i++ }
            if (c != 0) c else a.atoms.size - b.atoms.size
        }
        a is Expression -> 1
        b is Expression -> -1
        else -> a.toString().compareTo(b.toString())
    }
}
