package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.ArrowType
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.compiler.frontend.ir.collectVariableNamesInto
import net.singularity.jetta.runtime.JettaProgram.UNIT_ATOM
import net.singularity.jetta.runtime.functions.JettaJit

/**
 * Builtins over atoms as terms: `car-atom`/`cdr-atom`/`cons-atom`/`decons-atom`, `is-var`,
 * `get-metatype`, `=alpha`, `sealed`, `atom-subst`, and the folds the stdlib builds on.
 */
object AtomOps {
    /** Replace every occurrence of the variable named [name] in [template] with [value]. */
    internal fun substituteVar(template: Atom, name: String, value: Atom): Atom = when (template) {
        is Variable -> if (template.name == name) value else template
        is Expression -> Expression(template.atoms.map { substituteVar(it, name, value) })
        else -> template
    }

    /**
     * `is-var` — True when [atom] is syntactically a variable (an unbound `$x`). Its
     * argument is unreduced (Atom param), so a variable arrives as a [Variable] rather
     * than its binding. Returns the boolean symbols hyperon uses.
     */
    @JvmStatic
    fun `is-var`(atom: Atom): Atom =
        if (atom.bare() is Variable) Symbol("True") else Symbol("False")

    /**
     * `size-atom` — the number of elements of an expression: `(size-atom (a b c))` → 3. A
     * non-expression is the reference's `(Error (size-atom a) Atom is not an ExpressionAtom)`.
     */
    @JvmStatic
    fun `size-atom`(atom: Atom): Atom = when (val e = atom.bare()) {
        is Expression -> Grounded(e.atoms.size)
        else -> Expression(Symbol("Error"), Expression(Symbol("size-atom"), e), Symbol("Atom is not an ExpressionAtom"))
    }

    /**
     * `car-atom` — the first element of a non-empty expression, e.g.
     * `(car-atom (a b c))` → `a`. An empty expression or a non-expression argument is an
     * error (hyperon returns an `(Error … )` atom), which we surface the same way.
     */
    @JvmStatic
    fun `car-atom`(atom: Atom): Atom {
        val e = atom.bare()
        return if (e is Expression && e.atoms.isNotEmpty()) e.atoms[0]
        else Expression(Symbol("Error"), atom, Symbol("car-atom expects a non-empty expression"))
    }

    /**
     * `cdr-atom` — the tail (all but the first element) of a non-empty expression, e.g.
     * `(cdr-atom (a b c))` → `(b c)`. Empty / non-expression argument is an error, as above.
     */
    @JvmStatic
    fun `cdr-atom`(atom: Atom): Atom {
        val e = atom.bare()
        return if (e is Expression && e.atoms.isNotEmpty()) Expression(atoms = e.atoms.drop(1))
        else Expression(Symbol("Error"), atom, Symbol("cdr-atom expects a non-empty expression"))
    }

    /**
     * `decons-atom` — split a non-empty expression into head and tail, as a TWO-element
     * expression: `(decons-atom (Cons X Nil))` → `(Cons (X Nil))` — the inverse of
     * `cons-atom`, destructurable by `(unify ($head $tail) …)`.
     */
    @JvmStatic
    fun `decons-atom`(atom: Atom): Atom {
        val e = atom.bare()
        return if (e is Expression && e.atoms.isNotEmpty())
            Expression(e.atoms[0], Expression(atoms = e.atoms.drop(1)))
        else Expression(Symbol("Error"), atom, Symbol("decons-atom expects a non-empty expression"))
    }

    /**
     * `cons-atom` — prepend an atom to an expression: `(cons-atom a (b c))` → `(a b c)`.
     * The inverse of `decons-atom`; a non-expression tail is an error.
     */
    @JvmStatic
    fun `cons-atom`(head: Atom, tail: Atom): Atom {
        val h = head.bare()
        val t = tail.bare()
        return if (t is Expression) Expression(atoms = listOf(h) + t.atoms)
        else Expression(Symbol("Error"), tail, Symbol("cons-atom expects an expression as its second argument"))
    }

    /**
     * `for-each-in-atom <expression> <function>` — apply [func] to every element of
     * [expr] for its effect, answering the unit atom `()`. Grounded for programs without
     * the stdlib, which defines it in MeTTa. Each application is built as a term and
     * JIT-evaluated, so a name like `println!` reaches its method.
     */
    @JvmStatic
    fun `for-each-in-atom`(expr: Atom, func: Atom): Atom {
        val items = (States.derefDeep(expr.bare()) as? Expression)?.atoms
            ?: return UNIT_ATOM
        val head = func.bare()
        for (item in items) JettaJit.eval(Expression(atoms = listOf(head, item)))
        return UNIT_ATOM
    }

    /**
     * `=alpha <a> <b>` — alpha-equivalence: the two terms are structurally equal up to a
     * consistent renaming of their variables, so `(=alpha (Father $X) (Father $Y))` is
     * True while `(=alpha (Father $X) (Son $X))` is False. The renaming must be a
     * bijection (see `Assertions.alphaEquivalent`).
     */
    @JvmStatic
    fun `=alpha`(a: Atom, b: Atom): Atom {
        val left = Matcher.resolveDeep(a.bare())
        val right = Matcher.resolveDeep(b.bare())
        return Symbol(if (Assertions.alphaEquivalent(left, right)) "True" else "False")
    }

    /** Counter for the fresh names [sealed] mints; global, so two seals never collide. */
    private val sealCounter = java.util.concurrent.atomic.AtomicInteger(0)

    /**
     * `sealed` — rename every variable in [atom] to a fresh one, except those listed in
     * [ignore] (the first argument is the list to leave alone, as hyperon documents it).
     * Both arguments are inert.
     */
    @JvmStatic
    fun sealed(ignore: Atom, atom: Atom): Atom {
        val keep = HashSet<String>()
        ignore.bare().collectVariableNamesInto(keep)
        val renamed = HashMap<String, Variable>()
        fun go(a: Atom): Atom = when (a) {
            is Variable ->
                if (a.name in keep) a
                else renamed.getOrPut(a.name) { Variable("${a.name}#${sealCounter.incrementAndGet()}") }
            is Expression -> Expression(a.atoms.map { go(it) })
            else -> a
        }
        return go(atom.bare())
    }

    /**
     * `atom-subst` — substitute [value] for the variable named by [variable] throughout
     * [template].
     *
     * Native because the stdlib's minimal-MeTTa definition binds the variable that `$var`'s
     * value names, which `chain` lowered onto `let` cannot express. As a builtin it shadows
     * that rule (see `Context.markDefinitionsShadowedByRuntime`).
     */
    @JvmStatic
    fun `atom-subst`(value: Atom, variable: Atom, template: Atom): Atom {
        val name = (variable.bare() as? Variable)?.name ?: return template
        return substituteVar(template.bare(), name, value.bare())
    }

    /**
     * `_minimal-foldl-atom <list> <init> <a> <b> <op> <space>` — the grounded fold the
     * reference `foldl-atom` stands on, and through it `add-atoms` / `add-reducts` /
     * `for-each-in-atom`.
     *
     * [a] and [b] are variables naming the two slots of the [op] template: each step
     * substitutes the accumulator for [a] and the element for [b], then evaluates the result.
     * Every argument arrives inert, so `(+ $a $b)` arrives as a template.
     *
     * The accumulator is a bag: a step yielding several results forks the fold. [space] is
     * ignored; the step is evaluated in the running program's space.
     *
     * Each step goes through [JettaJit.eval], whose cache is keyed on the step's text, so a
     * fold over N elements is N compilations.
     */
    @JvmStatic
    fun `_minimal-foldl-atom`(
        list: Atom,
        init: Atom,
        a: Atom,
        b: Atom,
        op: Atom,
        @Suppress("UNUSED_PARAMETER") space: Atom,
    ): List<Atom> {
        val elements = (list.bare() as? Expression)?.atoms ?: return listOf(init.bare())
        val aName = (a.bare() as? Variable)?.name ?: return listOf(init.bare())
        val bName = (b.bare() as? Variable)?.name ?: return listOf(init.bare())
        val template = op.bare()

        var accumulators = listOf(init.bare())
        for (element in elements) {
            accumulators = accumulators.flatMap { acc ->
                val step = substituteVar(substituteVar(template, aName, acc), bName, element)
                JettaJit.eval(step)
            }
            if (accumulators.isEmpty()) return emptyList()
        }
        return accumulators
    }

    /**
     * `get-metatype` — which of MeTTa's four kinds of atom [atom] is. The argument is inert,
     * as in hyperon, so `(get-metatype (+ 1 2))` is `Expression`. `ArrowType` is the IR
     * node for the surface expression `(-> A B)`, so it answers `Expression` too.
     */
    @JvmStatic
    fun `get-metatype`(atom: Atom): Atom = when (atom.bare()) {
        is Variable -> Symbol("Variable")
        is Expression, is ArrowType -> Symbol("Expression")
        is Grounded<*> -> Symbol("Grounded")
        else -> Symbol("Symbol")
    }
}
