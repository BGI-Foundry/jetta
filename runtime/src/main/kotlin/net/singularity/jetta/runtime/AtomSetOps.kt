package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.bare

/**
 * The reference stdlib's multiset operations over expressions: `unique-atom`, `union-atom`,
 * `intersection-atom`, `subtraction-atom`.
 *
 * They are multiset operations, as in hyperon: `(intersection-atom (a b c c) (b c c c d))` is
 * `(b c c)`, and `(union-atom (a b b c) (b c c d))` is plain concatenation. Only `unique-atom`
 * collapses repeats. Element order follows the first operand.
 *
 * A non-expression operand answers `(Error (op …) "Atom is not an ExpressionAtom")`, hyperon's
 * own wording.
 */
object AtomSetOps {


    /**
     * A structural key for multiset bookkeeping: `Variable` equality is identity-only, and a
     * `BoundAtom` wrapper compares unequal to the atom it carries.
     */
    private fun key(a: Atom): Any? = when (val v = a.bare()) {
        is Expression -> v.atoms.map { key(it) }
        is Symbol -> "S:" + v.name
        is Special -> "P:" + v.value
        is Variable -> "V:" + v.name
        // The atom itself: a number keys by its promoted value, so `1` and `1.0` are one element.
        is Grounded<*> -> v
        else -> v.toString()
    }

    private fun notAnExpression(op: String, args: List<Atom>): Atom =
        Expression(
            Symbol("Error"),
            Expression(atoms = listOf(Symbol(op)) + args),
            Grounded("Atom is not an ExpressionAtom"),
        )

    private fun elementsOf(a: Atom): List<Atom>? = (a.bare() as? Expression)?.atoms

    /** Duplicates removed, first occurrence kept, order preserved. */
    @JvmStatic
    fun `unique-atom`(a: Atom): Atom {
        val xs = elementsOf(a) ?: return notAnExpression("unique-atom", listOf(a))
        val seen = HashSet<Any?>()
        return Expression(atoms = xs.filter { seen.add(key(it)) })
    }

    /** Plain concatenation — duplicates on both sides survive. */
    @JvmStatic
    fun `union-atom`(a: Atom, b: Atom): Atom {
        val xs = elementsOf(a) ?: return notAnExpression("union-atom", listOf(a, b))
        val ys = elementsOf(b) ?: return notAnExpression("union-atom", listOf(a, b))
        return Expression(atoms = xs + ys)
    }

    /** Multiset intersection: an element survives as many times as both sides hold it. */
    @JvmStatic
    fun `intersection-atom`(a: Atom, b: Atom): Atom {
        val xs = elementsOf(a) ?: return notAnExpression("intersection-atom", listOf(a, b))
        val ys = elementsOf(b) ?: return notAnExpression("intersection-atom", listOf(a, b))
        val available = counts(ys)
        val out = ArrayList<Atom>()
        for (x in xs) {
            val k = key(x)
            val n = available[k] ?: 0
            if (n > 0) {
                available[k] = n - 1
                out.add(x)
            }
        }
        return Expression(atoms = out)
    }

    /** Multiset difference: each occurrence on the right cancels one occurrence on the left. */
    @JvmStatic
    fun `subtraction-atom`(a: Atom, b: Atom): Atom {
        val xs = elementsOf(a) ?: return notAnExpression("subtraction-atom", listOf(a, b))
        val ys = elementsOf(b) ?: return notAnExpression("subtraction-atom", listOf(a, b))
        val toRemove = counts(ys)
        val out = ArrayList<Atom>()
        for (x in xs) {
            val k = key(x)
            val n = toRemove[k] ?: 0
            if (n > 0) toRemove[k] = n - 1 else out.add(x)
        }
        return Expression(atoms = out)
    }

    private fun counts(xs: List<Atom>): HashMap<Any?, Int> {
        val m = HashMap<Any?, Int>()
        for (x in xs) m.merge(key(x), 1, Int::plus)
        return m
    }
}
