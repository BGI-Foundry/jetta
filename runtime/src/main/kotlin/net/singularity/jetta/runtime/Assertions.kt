package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.groundedValueHash
import net.singularity.jetta.compiler.frontend.ir.groundedValuesEqual
import net.singularity.jetta.compiler.frontend.ir.isQuoteForm

object Assertions {
    /**
     * Comparison key for a free [net.singularity.jetta.compiler.frontend.ir.Variable].
     * `Variable` equality is identity, but same-named variables (the `$n` on each side of
     * `(assertEqual (Add $n Z) $n)`) must compare equal here.
     */
    private data class VarKey(val name: String)

    /**
     * Comparison key for a normalized [Expression]. Distinct from a plain [List], which
     * means a bag of results, so [normalizeActualResults] does not split one expression.
     */
    private data class ExprKey(val atoms: List<Any?>)

    /** A number compares as one hyperon `Number`: `3` equals `3.0` (see [groundedValuesEqual]). */
    private class NumKey(val value: Number) {
        override fun equals(other: Any?): Boolean = other is NumKey && groundedValuesEqual(value, other.value)
        override fun hashCode(): Int = groundedValueHash(value)
        override fun toString(): String = value.toString()
    }

    private fun normalize(value: Any?): Any? =
        when (val value = States.deref(value)) {
            is BoundAtom -> normalize(value.atom)
            is Grounded<*> -> normalize(value.value)
            is Number -> NumKey(value)
            // Booleans: `Grounded<Boolean>`, raw Boolean and the symbols `True`/`False` all compare equal.
            is net.singularity.jetta.compiler.frontend.ir.Symbol -> when (value.name) {
                "True" -> true
                "False" -> false
                else -> value
            }
            is net.singularity.jetta.compiler.frontend.ir.Variable -> VarKey(value.name)
            // Recurse so nested variables compare by name too: `(S $n)` vs `(S $n)`.
            is Expression -> ExprKey(value.atoms.map { normalize(it) })
            is List<*> -> value.map { normalize(it) }
            else -> value
        }

    private fun normalizeActualResults(actual: Any?): List<Any?> =
        when (val normalized = normalize(actual)) {
            is List<*> -> normalized.map { normalize(it) }
            null -> emptyList()
            else -> listOf(normalized)
        }

    private fun unquote(atom: Any?): Any? =
        if (atom is Atom && atom.isQuoteForm()) {
            atom.atoms[1]
        } else {
            atom
        }

    private fun decodeExpectedResults(expected: Any?): List<Any?> {
        val syntax = unquote(expected)
        return when (syntax) {
            is Expression -> decodeExpectedResultsExpression(syntax)
            null -> emptyList()
            else -> listOf(normalize(syntax))
        }
    }

    private fun decodeExpectedResultsExpression(expression: Expression): List<Any?> {
        if (expression.atoms.isEmpty()) return emptyList()

        val head = expression.atoms[0]
        if (expression.isQuoteForm()) {
            return listOf(normalize(expression.atoms[1]))
        }

        if (head is net.singularity.jetta.compiler.frontend.ir.Special &&
            head.value == Predefined.SEQ
        ) {
            return expression.atoms.drop(1).map { normalize(unquote(it)) }
        }

        return expression.atoms.map { normalize(unquote(it)) }
    }

    /**
     * Multiset (bag) equality: order-insensitive, multiplicity-sensitive, as hyperon's
     * `assertEqual` (built on `subtraction-atom`). Non-deterministic result order is not
     * guaranteed, so an ordered comparison would be wrong.
     */
    private fun bagsEqual(a: List<Any?>, b: List<Any?>): Boolean =
        a.size == b.size && a.groupingBy { it }.eachCount() == b.groupingBy { it }.eachCount()

    /** Answers the unit atom `()`, as the reference does, so the call is a value like any other. */
    @JvmStatic
    fun assertEqual(actual: Any?, expected: Any?): Atom {
        // Both sides are bags of results: a scalar `Plato` is the singleton bag, so it equals a
        // multivalued `[Plato]`.
        val actualBag = normalizeActualResults(actual)
        val expectedBag = normalizeActualResults(expected)
        if (!bagsEqual(actualBag, expectedBag)) {
            throw AssertionError(
                buildString {
                    append("assertEqual failed")
                    // The raw values, not their comparison keys: a key prints as `ExprKey(…)`.
                    append("\nExpected: ")
                    append(unwrap(expected))
                    append("\nActual:   ")
                    append(unwrap(actual))
                }
            )
        }
        return JettaProgram.UNIT_ATOM
    }

    /** Answers the unit atom `()`, like [assertEqual]. */
    @JvmStatic
    fun assertEqualToResult(actual: Any?, expected: Any?): Atom {
        val normalizedActual = normalizeActualResults(actual)
        val normalizedExpected = decodeExpectedResults(expected)
        if (!bagsEqual(normalizedActual, normalizedExpected)) {
            throw AssertionError(
                buildString {
                    append("assertEqualToResult failed")
                    append("\nExpected results: ")
                    append(unwrap(unquote(expected)))
                    append("\nActual results:   ")
                    append(unwrap(actual))
                }
            )
        }
        return JettaProgram.UNIT_ATOM
    }

    // --- the `_assert-results-are-*` family -----------------------------------------------

    /**
     * Alpha-equivalence: [a] and [b] are structurally equal up to a consistent RENAMING of their
     * variables: `(Father $X)` ~ `(Father $Y)`, but not `(Son $X)`. The renaming must be a
     * bijection, hence both directions are tracked (else `(f $a $b)` ~ `(f $c $c)`).
     *
     * Shared by the `=alpha` builtin ([JettaProgram]) and the alpha asserts below.
     */
    internal fun alphaEquivalent(
        a: Atom,
        b: Atom,
        forward: MutableMap<String, String> = HashMap(),
        backward: MutableMap<String, String> = HashMap(),
    ): Boolean = when {
        a is Variable && b is Variable -> {
            val f = forward.putIfAbsent(a.name, b.name) ?: b.name
            val r = backward.putIfAbsent(b.name, a.name) ?: a.name
            f == b.name && r == a.name
        }
        a is Variable || b is Variable -> false
        a is Expression && b is Expression ->
            a.atoms.size == b.atoms.size &&
                a.atoms.indices.all { alphaEquivalent(a.atoms[it], b.atoms[it], forward, backward) }
        a is Expression || b is Expression -> false
        else -> a == b
    }

    private fun unwrap(value: Any?): Any? =
        when (val v = States.deref(value)) {
            is BoundAtom -> unwrap(v.atom)
            else -> v
        }

    /**
     * The bag of results in an argument of the `_assert-results-are-*` family.
     *
     * The library passes a collapsed tuple (an `Expression` of results), which arrives here as
     * a one-element multivalued `List` holding the tuple. A `List` of any other size (a direct
     * call) is taken as the bag itself.
     */
    private fun resultBag(value: Any?): List<Atom> {
        val v = unwrap(value)
        if (v is List<*>) {
            return if (v.size == 1) resultBag(v[0]) else v.mapNotNull { unwrap(it) as? Atom }
        }
        return when (v) {
            is Expression -> v.atoms
            is Atom -> listOf(v)
            else -> emptyList()
        }
    }

    /**
     * Multiset equality under an arbitrary [eq] (the reference's `compare_vec_no_order`): each
     * element joins the first bucket whose representative it is [eq]-equal to; the bags are
     * equal when every bucket's two counts agree. Hash grouping cannot do this, since alpha
     * equivalence has no canonical key.
     */
    private fun bagsEqualBy(
        actual: List<Atom>,
        expected: List<Atom>,
        eq: (Atom, Atom) -> Boolean,
    ): Boolean {
        if (actual.size != expected.size) return false
        val representatives = mutableListOf<Atom>()
        val counts = mutableListOf<IntArray>()
        fun bucketOf(atom: Atom): IntArray {
            val existing = representatives.indexOfFirst { eq(it, atom) }
            if (existing >= 0) return counts[existing]
            representatives.add(atom)
            return IntArray(2).also { counts.add(it) }
        }
        actual.forEach { bucketOf(it)[0]++ }
        expected.forEach { bucketOf(it)[1]++ }
        return counts.all { it[0] == it[1] }
    }

    /**
     * The shared body of the four `_assert-results-are-*` entry points: compare two result bags
     * and answer the unit atom, or fail.
     *
     * The reference answers `(Error <assert> <report>)` on a mismatch; we throw, as [assertEqual]
     * does, so a failing assert can never pass silently as an inert term.
     */
    private fun compareResults(
        name: String,
        actual: Any?,
        expected: Any?,
        assert: Any?,
        message: Any?,
        eq: (Atom, Atom) -> Boolean,
    ): Atom {
        val actualBag = resultBag(actual)
        val expectedBag = resultBag(expected)
        if (!bagsEqualBy(actualBag, expectedBag, eq)) {
            throw AssertionError(
                buildString {
                    append(name)
                    append(" failed")
                    if (message != null) {
                        append("\n")
                        append(unwrap(message))
                    } else {
                        append("\nExpected: ")
                        append(expectedBag)
                        append("\nGot:      ")
                        append(actualBag)
                    }
                    append("\nIn:       ")
                    append(unwrap(assert))
                }
            )
        }
        return JettaProgram.UNIT_ATOM
    }

    /** Structural equality of two results, under the coercions [normalize] applies. */
    private fun resultsEqual(a: Atom, b: Atom): Boolean = normalize(a) == normalize(b)

    /** Alpha-equivalence of two results, with any bindings resolved first (as `=alpha` does). */
    private fun resultsAlphaEqual(a: Atom, b: Atom): Boolean =
        alphaEquivalent(Matcher.resolveDeep(a), Matcher.resolveDeep(b))

    /**
     * `_assert-results-are-equal <actual-results> <expected-results> <assert>` — the grounded
     * comparison hyperon's `stdlib.metta` builds every `assertEqual*` on. [assert] is the
     * assert's own term, for the message; it is inert in `Externals` because reducing it would
     * re-enter the assert forever.
     */
    @JvmStatic
    fun `_assert-results-are-equal`(actual: Any?, expected: Any?, assert: Atom): Atom =
        compareResults("_assert-results-are-equal", actual, expected, assert, null, ::resultsEqual)

    /** [_assert-results-are-equal] with the caller's own failure message. */
    @JvmStatic
    fun `_assert-results-are-equal-msg`(
        actual: Any?,
        expected: Any?,
        assert: Atom,
        message: Atom,
    ): Atom =
        compareResults("_assert-results-are-equal-msg", actual, expected, assert, message, ::resultsEqual)

    /** [_assert-results-are-equal], comparing up to a renaming of variables. */
    @JvmStatic
    fun `_assert-results-are-alpha-equal`(actual: Any?, expected: Any?, assert: Atom): Atom =
        compareResults(
            "_assert-results-are-alpha-equal", actual, expected, assert, null, ::resultsAlphaEqual,
        )

    /** [_assert-results-are-alpha-equal] with the caller's own failure message. */
    @JvmStatic
    fun `_assert-results-are-alpha-equal-msg`(
        actual: Any?,
        expected: Any?,
        assert: Atom,
        message: Atom,
    ): Atom =
        compareResults(
            "_assert-results-are-alpha-equal-msg", actual, expected, assert, message,
            ::resultsAlphaEqual,
        )
}
