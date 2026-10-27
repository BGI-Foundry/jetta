package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.StateCell
import java.util.concurrent.atomic.AtomicLong

/**
 * MeTTa's runtime type-inference engine. MeTTa types are ordinary `Atom` terms (`Number`,
 * `%Undefined%`, `(Vec $t $x)` …), not the erased JVM
 * [net.singularity.jetta.compiler.frontend.ir.GroundedType] layer used by codegen; the engine works
 * over atoms and the `:` facts of the running program's space.
 *
 *  - [inferType] — the type of an atom (first declaration), or `null` when it is ill-typed.
 *  - [inferTypes] — every type, as `get-type` answers it (empty bag = ill-typed).
 *  - [unify] — unification of two terms over a variable→term substitution.
 *  - [checkApp] — the first positional `BadArgType` of an application.
 */
object TypeEngine {

    private val NUMBER = Symbol("Number")
    private val STRING = Symbol("String")
    private val BOOL = Symbol("Bool")
    private val UNDEF = Symbol("%Undefined%")
    private val STATE_MONAD = Symbol("StateMonad")
    private const val UNDEF_NAME = "%Undefined%"
    private const val ATOM_META_NAME = "Atom"

    /** Monotonic source of globally-unique variable suffixes for [instantiate]. */
    private val freshCounter = AtomicLong(0)

    // --- surface-name helper --------------------------------------------------------------

    /**
     * The surface text of a leaf. A `Symbol` and a `Special` with the same text (notably the
     * arrow `->`, stored as `Special` in a `:` fact but potentially reached as either) denote
     * the same type-level name, so all name comparisons go through this rather than `==`.
     */
    private fun nameOf(a: Atom): String? = when (a) {
        is Symbol -> a.name
        is Special -> a.value
        else -> null
    }

    private fun isUndef(a: Atom): Boolean = nameOf(a) == UNDEF_NAME

    /**
     * `Atom` is the meta-type: a parameter declared `Atom` takes its argument as a term, so the
     * argument's type (even its well-typedness) is not checked. Deliberately not folded into
     * [isUndef]/[unify], which the pattern paths (`letMatch`, `if-unify`) share — there a wildcard
     * `Atom` would make the symbol match any term. Only the arrow-apply loops consult it.
     */
    private fun isMetaAtom(t: Atom): Boolean = nameOf(t) == ATOM_META_NAME

    // --- unification ----------------------------------------------------------------------

    /** Resolve [a] through the substitution [s] until it is not a bound variable. */
    private fun walk(a: Atom, s: Map<String, Atom>): Atom =
        if (a is Variable && s.containsKey(a.name)) walk(s[a.name]!!, s) else a

    private fun boolOf(a: Atom): Boolean? = when (a) {
        is Grounded<*> -> a.value as? Boolean
        is Symbol -> when (a.name) { "True" -> true; "False" -> false; else -> null }
        else -> null
    }

    /**
     * Robinson unification. [s] maps a variable name to its bound term and is extended in place.
     * `%Undefined%` is the gradual-typing wildcard: it unifies with anything and binds nothing.
     * There is no occurs-check; fresh instantiation ([instantiate]) prevents cross-use capture.
     */
    fun unify(a0: Atom, b0: Atom, s: MutableMap<String, Atom>): Boolean {
        val a = walk(a0, s)
        val b = walk(b0, s)
        if (isUndef(a) || isUndef(b)) return true
        if (a is Variable) {
            if (!(b is Variable && b.name == a.name)) s[a.name] = b
            return true
        }
        if (b is Variable) {
            s[b.name] = a
            return true
        }
        return when {
            a is Expression && b is Expression ->
                a.atoms.size == b.atoms.size && a.atoms.indices.all { unify(a.atoms[it], b.atoms[it], s) }
            a is Expression || b is Expression -> false
            // A boolean is either a `Grounded<Boolean>` or the symbol `True`/`False` read back
            // from data; they are one value, as in `Assertions.normalize`.
            boolOf(a) != null && boolOf(b) != null -> boolOf(a) == boolOf(b)
            a is Grounded<*> && b is Grounded<*> -> a.value == b.value
            a is Grounded<*> || b is Grounded<*> -> false
            else -> nameOf(a) != null && nameOf(a) == nameOf(b) // Symbol/Special by text
        }
    }

    /**
     * Apply [s] to [a] and reduce any grounded-operator sub-expression that became computable
     * after substitution (bottom-up, so `(VecN String (+ $x 1))` with `$x=1` becomes
     * `(VecN String 2)`). A non-operator head, wrong arity, or a non-numeric operand leaves the
     * sub-expression inert — matching hyperon's "unreduced unless computable" rule.
     */
    private fun applySubst(a: Atom, s: Map<String, Atom>): Atom {
        val w = walk(a, s)
        return when (w) {
            is Expression -> reduceGroundedExpr(Expression(atoms = w.atoms.map { applySubst(it, s) }))
            else -> w
        }
    }

    /**
     * Resolve [a] through the substitution [s] (walk, substitute into sub-terms, reduce grounded
     * ops). Used after [unify] to read pattern variables' bindings back out (e.g. `letMatch`).
     */
    fun resolve(a: Atom, s: Map<String, Atom>): Atom = applySubst(a, s)

    /** Reduce a 3-element `(op x y)` grounded-op expression to its value, else return it as-is. */
    private fun reduceGroundedExpr(e: Expression): Atom {
        if (e.atoms.size != 3) return e
        val op = nameOf(e.atoms[0]) ?: return e
        return GroundedOps.apply(op, e.atoms[1], e.atoms[2]) ?: e
    }

    /**
     * Rename every variable in [t] to a globally-fresh name, consistently within [t]. Called on
     * each fetch of a variable-carrying `:` declaration so that variables from different
     * declarations — and different *uses* of the same declaration — never collide (e.g. the two
     * `Nil`s in `(Cons 5 (Cons 6 Nil))` each get their own `$a`).
     */
    private fun instantiate(t: Atom): Atom {
        val ren = HashMap<String, Variable>()
        fun go(a: Atom): Atom = when (a) {
            is Variable -> ren.getOrPut(a.name) { Variable("${a.name}#${freshCounter.incrementAndGet()}") }
            is Expression -> Expression(atoms = a.atoms.map { go(it) })
            else -> a
        }
        return go(t)
    }

    private fun carriesVariable(a: Atom): Boolean = when (a) {
        is Variable -> true
        is Expression -> a.atoms.any { carriesVariable(it) }
        else -> false
    }

    /**
     * A declared type, with "does it need freshening?" decided once when the index is built. A
     * ground type is handed back shared, without [instantiate]: `unify` only reads a type term and
     * `applySubst` builds anew, so nobody mutates it.
     */
    private class Decl(val type: Atom, val ground: Boolean)

    private fun Decl.fetch(): Atom = if (ground) type else instantiate(type)

    // --- arrow helpers --------------------------------------------------------------------

    private fun arrow(vararg ts: Atom): Atom = Expression(atoms = listOf(Special(Predefined.ARROW)) + ts.toList())
    private fun isArrow(t: Atom): Boolean =
        t is Expression && t.atoms.isNotEmpty() && nameOf(t.atoms[0]) == Predefined.ARROW
    private fun arrowParams(t: Atom): List<Atom> = (t as Expression).atoms.subList(1, t.atoms.size - 1)
    private fun arrowReturn(t: Atom): Atom = (t as Expression).atoms.last()

    // --- leaf types -----------------------------------------------------------------------

    private fun typeOfLiteral(g: Grounded<*>): Atom = when (g.value) {
        is Int, is Long, is Double -> NUMBER
        is String -> STRING
        is Boolean -> BOOL
        else -> UNDEF
    }

    /**
     * Built-in operator arrow types. Arithmetic and ordering are numeric (`(-> Number Number …)`).
     * Equality `==`/`!=` is `(-> $t $t Bool)` as in hyperon, so `(== 5 "S")` is `BadArgType` at
     * position 2. A fresh `$t` per call avoids colliding with variables in the checked arguments.
     */
    private fun builtinType(op: String): Atom? = when (op) {
        "+", "-", "*", "/", "div", "%", "mod" -> arrow(NUMBER, NUMBER, NUMBER)
        "<", ">", "<=", ">=" -> arrow(NUMBER, NUMBER, BOOL)
        "==", "!=" -> Variable("_eqT#${freshCounter.incrementAndGet()}").let { arrow(it, it, BOOL) }
        "and", "or", "xor" -> arrow(BOOL, BOOL, BOOL)
        "not" -> arrow(BOOL, BOOL)
        // State signatures, verbatim from hyperon's stdlib: a state is `(StateMonad <content type>)`,
        // and `change-state!` rejects a value of another type (`(BadArgType 2 …)`).
        "new-state" -> freshStateVar().let { arrow(it, stateMonad(it)) }
        "get-state" -> freshStateVar().let { arrow(stateMonad(it), it) }
        "change-state!" -> freshStateVar().let { arrow(stateMonad(it), it, stateMonad(it)) }
        else -> null
    }

    private fun freshStateVar(): Variable = Variable("_stT#${freshCounter.incrementAndGet()}")

    private fun stateMonad(t: Atom): Atom = Expression(atoms = listOf(STATE_MONAD, t))

    /**
     * The type of a leaf name: a built-in operator arrow, else its `:`-declared type
     * (fresh-instantiated), else `%Undefined%` (gradual typing — an undeclared symbol is not an
     * error, it simply has no known type).
     */
    private fun typeOfSymbol(sym: Atom, atoms: List<Atom>): Atom {
        nameOf(sym)?.let { builtinType(it) }?.let { return it }
        return declaredType(sym, atoms) ?: UNDEF
    }

    /**
     * The type a `:` fact declares for [subject] verbatim — fresh-instantiated when it carries
     * variables, as it sits in the space when it does not — or null when no fact declares one.
     */
    private fun declaredType(subject: Atom, atoms: List<Atom>): Atom? =
        declarations(atoms).leaf[subject]?.fetch()

    /**
     * A subject need not be a leaf: `(: (A B) PairAB)` types a whole expression, which is what
     * gives `(new-state (A B))` the type `(StateMonad PairAB)` — read as an application, `(A B)`
     * has no arrow-typed head and is simply ill-typed.
     */
    private fun compoundType(subject: Atom, atoms: List<Atom>): Atom? =
        declarations(atoms).compound[subject]?.fetch()

    private class Declarations(
        val size: Int,
        val first: Atom?,
        val last: Atom?,
        val leaf: Map<Atom, Decl>,
        val compound: Map<Atom, Decl>,
        /** EVERY declaration per subject, in space order — only [inferTypes] reads these. */
        val leafAll: Map<Atom, List<Decl>> = emptyMap(),
        val compoundAll: Map<Atom, List<Decl>> = emptyMap(),
    )

    /**
     * Every `:` fact, indexed by its subject — leaf subjects (`(: Z Nat)`) apart from compound ones
     * (`(: (A B) PairAB)`). Type checking runs on every call of a declared function, so neither
     * lookup may scan the space.
     *
     * The cache holds one index, keyed by the list's length plus the identity of its first and last
     * atom. Length alone is not enough: this object is global, and two different spaces of equal
     * size would read each other's declarations. Identity makes the key exact for every way a space
     * changes (`add-atom`/`import!` append new objects, `remove` shortens, a watermark prefix is a
     * sublist). `putIfAbsent` keeps a subject's first declaration, as space order requires.
     */
    private fun declarations(atoms: List<Atom>): Declarations {
        val cached = decls
        if (cached.size == atoms.size &&
            cached.first === atoms.firstOrNull() &&
            cached.last === atoms.lastOrNull()
        ) return cached

        val leaf = HashMap<Atom, Decl>()
        val compound = HashMap<Atom, Decl>()
        val leafAll = HashMap<Atom, MutableList<Decl>>()
        val compoundAll = HashMap<Atom, MutableList<Decl>>()
        for (a in atoms) {
            if (a !is Expression || a.atoms.size < 3) continue
            if (nameOf(a.atoms[0]) != Predefined.TYPE) continue
            val subject = a.atoms[1]
            val declared = a.atoms[2]
            val decl = Decl(declared, !carriesVariable(declared))
            (if (subject is Expression) compound else leaf).putIfAbsent(subject, decl)
            (if (subject is Expression) compoundAll else leafAll)
                .getOrPut(subject) { mutableListOf() }.add(decl)
        }
        return Declarations(atoms.size, atoms.firstOrNull(), atoms.lastOrNull(), leaf, compound, leafAll, compoundAll)
            .also { decls = it }
    }

    @Volatile
    private var decls: Declarations = Declarations(-1, null, null, emptyMap(), emptyMap())

    // --- inference ------------------------------------------------------------------------

    /**
     * Infer the MeTTa type of [atom] against the `:` facts in [atoms], or `null` if ill-typed.
     * An application `(f a…)` looks up `f`'s arrow type, unifies each argument's inferred type
     * against the corresponding parameter, and substitutes the accumulated bindings into the
     * return type. Arity mismatch, a unification failure, or a non-arrow head applied to
     * arguments all mean ill-typed (`null`).
     */
    fun inferType(atom: Atom, atoms: List<Atom>): Atom? {
        val a = if (atom is BoundAtom) atom.atom else atom
        return when (a) {
            // A state atom is typed by what it currently holds: `(StateMonad PairAB)` for a cell
            // holding `(A B)` with `(: (A B) PairAB)` in scope.
            is Grounded<*> -> when (val v = a.value) {
                is StateCell -> inferType(v.value, atoms)?.let { stateMonad(it) }
                else -> typeOfLiteral(a)
            }
            is Variable -> UNDEF
            is Symbol, is Special -> typeOfSymbol(a, atoms)
            // Read as an application first; only a form that is not a well-typed application
            // asks whether some `:` fact types it verbatim.
            is Expression -> inferApp(a, atoms)
                ?: compoundType(a, atoms)
            else -> UNDEF
        }
    }

    private fun inferApp(a: Expression, atoms: List<Atom>): Atom? {
        if (a.atoms.isEmpty()) return UNDEF
        val head = a.atoms[0]
        // A view, not a copy: this runs on every argument of every checked call.
        val args = a.atoms.subList(1, a.atoms.size)

        // `=`-equality typing: `(= x y)` is well-typed (type `%Undefined%`) iff both sides
        // have a type and those types unify; otherwise ill-typed. Equalities are of Atom type in
        // hyperon, which unifies with anything — modelled here as the `%Undefined%` result.
        if (nameOf(head) == Predefined.PATTERN && args.size == 2) {
            val tx = inferType(args[0], atoms) ?: return null
            val ty = inferType(args[1], atoms) ?: return null
            return if (unify(tx, ty, HashMap())) UNDEF else null
        }

        val headType = inferType(head, atoms) ?: return null
        if (!isArrow(headType)) {
            // A non-arrow head applied to no arguments is just that leaf's type; applied to
            // arguments it is ill-typed (you cannot apply a non-function).
            return if (args.isEmpty()) headType else null
        }
        val params = arrowParams(headType)
        val ret = arrowReturn(headType)
        if (params.size != args.size) return null
        val s = HashMap<String, Atom>()
        for (i in args.indices) {
            if (isMetaAtom(params[i])) continue
            val at = inferType(args[i], atoms) ?: return null
            if (!unify(params[i], at, s)) return null
        }
        return applySubst(ret, s)
    }

    /**
     * Every type of [atom], as `get-type` answers it — a bag, in the reference's order. Unlike
     * [inferType] (first declaration only), a symbol declared twice has both types, an application
     * gets one type per way its head's and arguments' types unify, and an expression whose head is
     * not a function is a tuple typed by its elements' types. An empty bag is ill-typed.
     */
    fun inferTypes(atom: Atom, atoms: List<Atom>): List<Atom> {
        val a = if (atom is BoundAtom) atom.atom else atom
        return when (a) {
            is Grounded<*>, is Variable -> listOfNotNull(inferType(a, atoms))
            is Symbol, is Special -> {
                nameOf(a)?.let { builtinType(it) }?.let { return listOf(it) }
                declarations(atoms).leafAll[a]?.map { it.fetch() } ?: listOf(UNDEF)
            }
            is Expression -> (inferAppTypes(a, atoms) +
                declarations(atoms).compoundAll[a].orEmpty().map { it.fetch() }).distinct()
            else -> listOf(UNDEF)
        }
    }

    private fun inferAppTypes(a: Expression, atoms: List<Atom>): List<Atom> {
        if (a.atoms.isEmpty()) return listOf(UNDEF)
        val head = a.atoms[0]
        val args = a.atoms.subList(1, a.atoms.size)
        if (nameOf(head) == Predefined.PATTERN && args.size == 2) return listOfNotNull(inferApp(a, atoms))
        val headTypes = inferTypes(head, atoms)
        val functionTypes = headTypes.filter { isArrow(it) }
        if (functionTypes.isEmpty()) {
            if (args.isEmpty()) return headTypes
            // A tuple, typed element by element; one `%Undefined%` element makes the whole tuple
            // `%Undefined%`, as in the reference: `(iron gold)` is `(Metal Metal)`, `(iron foo)`
            // is `%Undefined%`.
            return a.atoms.fold(listOf(emptyList<Atom>())) { acc, element ->
                val options = inferTypes(element, atoms)
                acc.flatMap { prefix -> options.map { prefix + it } }
            }.map { types -> if (types.any { isUndef(it) }) UNDEF else Expression(atoms = types) }
                .distinct()
        }
        val out = mutableListOf<Atom>()
        for (ft in functionTypes) {
            val params = arrowParams(ft)
            if (params.size != args.size) continue
            fun go(i: Int, s: Map<String, Atom>) {
                if (i == args.size) { out.add(applySubst(arrowReturn(ft), s)); return }
                if (isMetaAtom(params[i])) { go(i + 1, s); return }
                for (at in inferTypes(args[i], atoms)) {
                    val next = HashMap(s)
                    if (unify(params[i], at, next)) go(i + 1, next)
                }
            }
            go(0, HashMap())
        }
        return out
    }

    // --- eval-time type checking ----------------------------------------------------------

    /**
     * A positional argument type-mismatch in an application, in the shape the reference suite
     * asserts: `(Error <expr> (BadArgType <pos> <expected> <actual>))`. [pos] is 1-based;
     * [expected] is the parameter type with the accumulated substitution applied at the point of
     * failure (e.g. `(List (-> Nat Nat))` when the tvar bound to `(-> Nat Nat)` earlier);
     * [actual] is the argument's inferred type.
     */
    data class TypeError(val pos: Int, val expected: Atom, val actual: Atom)

    /**
     * Type-check an application `(f a…)` against the `:` facts in [atoms], returning the FIRST
     * argument mismatch as a [TypeError], or `null` when it is well-typed / not a checkable
     * application. Mirrors [inferApp]'s arrow-apply loop but reports where unification fails.
     * A non-arrow head, an arity mismatch, or an ill-typed argument yields `null`: none of those
     * is a positional error.
     */
    fun checkApp(atom: Atom, atoms: List<Atom>): TypeError? {
        val a = if (atom is BoundAtom) atom.atom else atom
        if (a !is Expression || a.atoms.isEmpty()) return null
        val head = a.atoms[0]
        val args = a.atoms.subList(1, a.atoms.size)
        val headType = inferType(head, atoms) ?: return null
        if (!isArrow(headType)) return null
        val params = arrowParams(headType)
        if (params.size != args.size) return null
        val s = HashMap<String, Atom>()
        for (i in args.indices) {
            if (isMetaAtom(params[i])) continue
            val at = inferType(args[i], atoms) ?: return null
            if (!unify(params[i], at, s)) {
                return TypeError(i + 1, applySubst(params[i], s), at)
            }
        }
        return null
    }

    /** Build the inert `(Error <callExpr> (BadArgType <pos> <expected> <actual>))` atom for [e]. */
    fun errorExpr(callExpr: Atom, e: TypeError): Atom =
        Expression(
            Symbol("Error"),
            callExpr,
            Expression(Symbol("BadArgType"), Grounded(e.pos), e.expected, e.actual),
        )
}
