package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.compiler.frontend.ir.operatorName
import net.singularity.jetta.runtime.JettaProgram.UNIT_ATOM
import net.singularity.jetta.runtime.functions.GroundedOps
import net.singularity.jetta.runtime.functions.JettaCallSite
import net.singularity.jetta.runtime.functions.ResidualStats
import net.singularity.jetta.runtime.functions.JettaFunction
import net.singularity.jetta.runtime.space.Space
import net.singularity.jetta.runtime.space.SpaceId
import net.singularity.jetta.runtime.space.SpaceImpl
import net.singularity.jetta.runtime.space.SpaceRegistry

/** Space builtins: `match` and its reducing variants, `add-atom`, `remove-atom`, `get-atoms`, `import!`. */
object Spaces {
    /**
     * Per-target-space set of module names already imported into it, so a repeated
     * `(import! &space M)` is idempotent (hyperon loads each module into a given space
     * once). Keyed by the resolved space name; reset per program in [JettaProgram.init].
     */
    private val importedModules = java.util.concurrent.ConcurrentHashMap<String, MutableSet<String>>()

    /** Called by [JettaProgram.init]. */
    internal fun reset() = importedModules.clear()

    /**
     * Match [src] against the space identified by [space].
     *
     * [space] is `Object`: codegen passes a baked String name directly, while a space reached
     * through a variable arrives as an [Atom] (`(match $space $pat $ret)`). See
     * [resolveSpaceName].
     *
     * [src] is an `Atom` so a bare-variable pattern (`(match &kb $x $x)`, matching every atom)
     * is legal; it bypasses the indexer. An [Expression] pattern takes the indexed path; any
     * other shape matches nothing.
     */
    @JvmStatic
    fun match(space: Any?, src: Atom, dst: Atom): List<Atom> {
        // A `bind!` token in the pattern or template denotes the atom it names (hyperon
        // substitutes tokens at parse time; here it happens at run time). The space reference
        // is resolved by name instead.
        val pattern = States.derefDeep(src)
        val template = States.derefDeep(dst)
        val target = spaceOf(space)
        return when (pattern) {
            is Expression -> target.match(pattern, template)
            is Variable -> target.getAtoms().map { atom ->
                Matcher.setBinding(pattern.name, atom) // upward propagation, mirroring SpaceImpl.match
                BoundAtom(AtomOps.substituteVar(template, pattern.name, atom), mutableMapOf(pattern.name to atom))
            }
            else -> emptyList()
        }
    }

    /** The space [space] names; see [resolveSpaceName]. */
    internal fun spaceOf(space: Any?): Space = SpaceRegistry.getOrCreate(SpaceId.FromModule(resolveSpaceName(space)))

    /**
     * Resolve a space reference to its registry name. Direct call sites pass a String;
     * indirect ones pass the [Atom] a variable is bound to — a `Symbol` whose name is the
     * space name (`&self` → the running program's name; `&kb`/`&wuspace` → that literal).
     */
    internal fun resolveSpaceName(space: Any?): String = when (space) {
        is String -> space
        is BoundAtom -> resolveSpaceName(space.atom)
        is Symbol -> if (space.name == "&self") JettaProgram.currentSpaceName ?: space.name else space.name
        else -> JettaProgram.selfSpaceName
    }

    /**
     * `add-atom` — add [atom] to [space] as data (the argument is typed `Atom`, so it is not
     * reduced, as in hyperon). Variables bound in the Matcher are substituted first, so
     * `(match … (add-atom &self (transitive $1 $2 $3)))` stores values, not free variables.
     * The atom joins the space's live indexes immediately, so a later `match` sees it.
     * Returns the unit atom `()`, so the result composes as data. [space] is `Object` for the
     * same reason as in [match].
     */
    @JvmStatic
    fun `add-atom`(space: Any?, atom: Atom): Atom {
        val resolved = Matcher.resolveDeep(atom)
        spaceOf(space).add(resolved as? Expression ?: Expression(listOf(resolved)))
        return UNIT_ATOM
    }

    /** `remove-atom` — remove the first atom structurally equal to [atom] from [space]. */
    @JvmStatic
    fun `remove-atom`(space: Any?, atom: Atom): Atom {
        val resolved = Matcher.resolveDeep(atom)
        spaceOf(space).remove(resolved as? Expression ?: Expression(listOf(resolved)))
        return UNIT_ATOM
    }

    /**
     * `get-atoms` — the non-deterministic bag of atoms [space] OWNS.
     *
     * Not what an `import!` delegates to: as in the reference, `(get-atoms &self)` with the
     * standard library imported answers only the program's own atoms. Every other query
     * reads through imports, so the library's declarations are visible to `match &self`.
     */
    @JvmStatic
    fun `get-atoms`(space: Any?): List<Atom> {
        val name = resolveSpaceName(space)
        val target = SpaceRegistry.getOrCreate(SpaceId.FromModule(name))
        // `&self` is ordered like `match &self`: a fact written below the running `!`-form is
        // not there yet.
        if (name == JettaProgram.currentSpaceName && target is SpaceImpl) {
            return target.getOwnVisibleAtoms(JettaProgram.currentWatermark)
        }
        return target.getOwnAtoms()
    }

    /**
     * `import!` — runtime, order-sensitive module import (hyperon semantics).
     *
     * `(import! &space M)` makes `&space` read through module `M`'s space from the point of
     * execution on; the module keeps its own space and nothing is copied, as in the
     * reference. So a `match &self` before the import does not see M's atoms and one after
     * does, `get-atoms` still answers only the program's own atoms, and `remove-atom` cannot
     * delete a fact the program does not own.
     *
     * The module's space is registered at [JettaProgram.init] from the manifest, or loaded on demand.
     * Import is idempotent per (space, module), as hyperon loads a module into a space once.
     * [module] is the unreduced module Symbol. Returns the unit atom `()`.
     */
    @JvmStatic
    fun `import!`(space: Any?, module: Atom): Atom {
        val spaceName = resolveSpaceName(space)
        val moduleName = when (val m = module.bare()) {
            is Symbol -> m.name
            is Grounded<*> -> m.value.toString()
            else -> m.toString()
        }
        val done = importedModules.getOrPut(spaceName) { java.util.concurrent.ConcurrentHashMap.newKeySet() }
        if (!done.add(moduleName)) return UNIT_ATOM

        val source = SpaceRegistry.get(SpaceId.FromModule(moduleName))
            ?: JettaProgram.loadModuleSpace(moduleName)
            ?: return UNIT_ATOM
        SpaceRegistry.register(SpaceId.FromModule(moduleName), source)

        SpaceRegistry.getOrCreate(SpaceId.FromModule(spaceName)).addDelegate(source)
        return UNIT_ATOM
    }

    /**
     * `matchReduce` — like [match], but each result is passed through [reduceGrounded].
     * Used when the match TEMPLATE is a grounded-operator expression, e.g.
     * `(match &kb (, (Venus orbit $x au) (Mars orbit $y au)) (- $y $x))`: match substitutes
     * the bindings to `(- 1.5 0.7)` but returns it inert; hyperon evaluates it (→ 0.8). The
     * rewriter routes such templates here instead of to plain `match`.
     */
    @JvmStatic
    fun matchReduce(space: Any?, src: Atom, dst: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("matchReduce", dst)
        return match(space, src, dst).map { reduceGrounded(it) }
    }

    /**
     * `matchReduceDeep` — like [matchReduce], but each result goes through the FULL
     * evaluator (space rules, special forms, multi-rule union) before the grounded-op pass.
     * Used when the template is a bare variable, which may bind a rule body that hyperon
     * evaluates: `(match &self (= (h 2) $x) $x)` answers the body's value, not the term.
     * Reduction runs in the current program's space; the queried space only supplies the atom.
     */
    @JvmStatic
    fun matchReduceDeep(space: Any?, src: Atom, dst: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("matchReduceDeep", dst)
        val here = JettaProgram.selfSpaceName
        return match(space, src, dst).flatMap { result ->
            JettaCallSite.reduceBag(here, result.bare()).map { reduceGrounded(it) }
        }
    }

    /**
     * `matchReduceTemplate` — match, then reduce each substituted TEMPLATE applicatively
     * ([JettaCallSite.reduceTemplateBag]).
     *
     * The rewriter routes here a template whose nested calls are written over the match's own
     * pattern variables: the compiled template lambda captures them before the match runs.
     * Substituted first and reduced after, the term is ordinary ground evaluation.
     * Each match contributes its template's whole result bag.
     */
    @JvmStatic
    fun matchReduceTemplate(space: Any?, src: Atom, dst: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("matchReduceTemplate", dst)
        val here = JettaProgram.selfSpaceName
        return match(space, src, dst).flatMap { result ->
            JettaCallSite.reduceTemplateBag(here, result.bare())
        }
    }

    /**
     * Reduce a fully-substituted grounded-operator expression to its value: nested
     * sub-expressions first (`(- 8 (/ 4 6.4))`), then the head operator via [GroundedOps].
     * A non-operator head, wrong arity, or a non-numeric operand leaves it inert, matching
     * hyperon's "unreduced unless computable" rule.
     */
    private fun reduceGrounded(atom: Atom): Atom {
        val inner = atom.bare()
        if (inner !is Expression || inner.atoms.isEmpty()) return atom
        // Applicative order: reduce the arguments whatever the head is — hyperon answers
        // `(ln 4)` for `(ln (+ 2 2))`.
        val reduced = inner.atoms.map { reduceGrounded(it) }
        if (reduced.size == 3) {
            val op = reduced[0].operatorName()
            // null means "not computable": fall through to the rebuilt term.
            if (op != null) GroundedOps.apply(op, reduced[1], reduced[2])?.let { return it }
        }
        // Nothing computed: keep the original atom (with its BoundAtom envelope) when no
        // argument changed.
        return if (reduced == inner.atoms) atom else Expression(reduced)
    }

    /**
     * `context-space` — the space of the current evaluation, which the stdlib threads into
     * `metta` / `get-type-space` / `add-atom`. Answers the running program's name rather than
     * the late-binding `&self`, so the result names the space current when it was called.
     */
    @JvmStatic
    fun `context-space`(): Atom = Symbol(JettaProgram.currentSpaceName ?: "&self")

    /**
     * Like [match], but each result is fed through [templateFn] for nested evaluation.
     * The template function receives the fully substituted template atom and returns
     * its evaluation result. Used for compiled `match`-with-template-call rewrites.
     */
    @JvmStatic
    fun matchEval(
        spaceName: String,
        src: Expression,
        dst: Atom,
        templateFn: JettaFunction,
    ): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("matchEval", dst)
        return SpaceRegistry.getOrCreate(SpaceId.FromModule(spaceName)).match(src, dst).flatMap { substituted ->
            val unwrapped = if (substituted is BoundAtom) {
                Matcher.installBindings(substituted.bindings)
                substituted.atom
            } else substituted
            @Suppress("UNCHECKED_CAST")
            templateFn.apply(arrayOf<Any?>(unwrapped)) as List<Atom>
        }
    }
}
