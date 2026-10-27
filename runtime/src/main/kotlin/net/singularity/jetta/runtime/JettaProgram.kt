package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.ArrowType
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.functions.GroundedOps
import net.singularity.jetta.runtime.functions.JettaCallSite
import net.singularity.jetta.runtime.functions.JettaFunction
import net.singularity.jetta.runtime.functions.JettaJit
import net.singularity.jetta.runtime.functions.JettaLinkRegistry
import net.singularity.jetta.runtime.functions.JitEnvRegistry
import net.singularity.jetta.runtime.functions.TypeEngine
import net.singularity.jetta.runtime.space.ManifestExtension
import net.singularity.jetta.runtime.space.ArtifactSource
import net.singularity.jetta.runtime.space.SpaceDirectorySerializer
import net.singularity.jetta.runtime.space.SpaceId
import net.singularity.jetta.runtime.space.SpaceImpl
import net.singularity.jetta.runtime.space.SpaceRegistry
import java.nio.file.Path
import kotlin.io.path.exists

open class JettaProgram {
    companion object {
        private var dataDir: Path = Path.of(".")

        /**
         * The space name of the program currently running (the last [init]) — the runtime
         * `&self`. JIT-eval bakes it into eval'd code. One running program per JVM;
         * `@Volatile` is visibility only.
         */
        @Volatile
        private var currentSpaceName: String? = null

        @JvmStatic
        fun currentSpaceName(): String? = currentSpaceName

        /**
         * Ordered-top-level-semantics watermark: the number of `&self` facts declared above the
         * running top-level `!`-run in source order; `< 0` means no filtering. Set by the
         * `set-watermark!` step `FunctionRewriter.mkMain` emits before each run, reset in [init].
         * Space queries, `get-type`, `get-doc` and type checks see only the atoms visible at the
         * run's position — hyperon's interleaved model. `@Volatile` is visibility only.
         */
        @Volatile
        private var currentWatermark: Int = -1

        /** The current ordered-top-level visibility cutoff; `< 0` = no filtering. Read by
         *  [net.singularity.jetta.runtime.space.SpaceImpl.match] to hide facts declared below the
         *  running `!`-form. */
        @JvmStatic
        fun currentWatermark(): Int = currentWatermark

        /**
         * The `set-watermark!` builtin — the generated per-run prologue for ordered top-level
         * semantics. [w] is a `Grounded<Int>` fact count, stored as the visibility cutoff.
         * Compiler-internal (emitted by `FunctionRewriter`); impure, so excluded from memoization
         * in `Emitter.impureGrounded`.
         */
        @JvmStatic
        fun `set-watermark!`(w: Atom): Atom {
            currentWatermark = ((w as? Grounded<*>)?.value as? Number)?.toInt() ?: -1
            // The first watermark is set before the first run it guards, so the store holds
            // exactly the static facts here — see SpaceImpl.sealStaticPrefix.
            (SpaceRegistry.getOrCreate(SpaceId.FromModule(currentSpaceName ?: "")) as? SpaceImpl)
                ?.sealStaticPrefix()
            return UNIT_ATOM
        }

        /**
         * Is the `=` rule at source ordinal [ordinal] visible to the current run? A compiled Match
         * branch consults this, so a rule declared below the running `!`-form is skipped. Only
         * rules preceded by a run emit the call; a watermark `< 0` makes every rule visible.
         */
        @JvmStatic
        fun isRuleVisible(ordinal: Int): Boolean {
            val wm = currentWatermark
            return wm < 0 || ordinal < wm
        }

        /**
         * Tokens bound by `bind!` (token name → bound atom, typically a state cell). Reset per
         * program in [init].
         */
        private val tokens = java.util.concurrent.ConcurrentHashMap<String, Atom>()

        /**
         * Per-target-space set of module names already imported into it, so a repeated
         * `(import! &space M)` is idempotent (hyperon loads each module into a given space
         * once). Keyed by the resolved space name; reset per program in [init].
         */
        private val importedModules = java.util.concurrent.ConcurrentHashMap<String, MutableSet<String>>()

        @JvmStatic
        fun setDataDir(path: Path) {
            dataDir = path
        }

        /**
         * Reset registry, clear binding stack, then load this program's storage
         * artefacts into the registry.
         *
         * Strategy dispatch happens via the manifest extension:
         *  - **deep-copy** — load `<programName>.jtsf` plus every `loadModules` entry, each
         *    registered under `SpaceId.FromModule(name)` as an independent [SpaceImpl], so
         *    mutations stay scoped to one module.
         *  - **alias** — not implemented.
         *
         * Without a manifest an empty space is registered under [programName].
         */
        @JvmStatic
        fun init(programName: String) = initInternal(programName, null, null)

        /**
         * Init with a space fingerprint baked into the compiled program (see `SpaceDigest`).
         * Emitted by the AOT `__main`. When artifacts are present, they must carry the
         * fingerprint the program was compiled against; a mismatch throws rather than running
         * against stale artifacts. Missing artifacts are tolerated (empty space): a program's
         * `=` rules are compiled to functions, so most never touch the space.
         */
        @JvmStatic
        fun init(programName: String, expectedAtomCount: Int, expectedContentHash: String) =
            initInternal(programName, expectedAtomCount, expectedContentHash)

        private fun initInternal(programName: String, expectedAtomCount: Int?, expectedContentHash: String?) {
            SpaceRegistry.reset()
            Matcher.clearTop()
            tokens.clear()
            importedModules.clear()
            currentSpaceName = programName
            currentWatermark = -1
            Pragmas.reset()

            // `-Djetta.dataDir=<dir>` points the loader at the artifacts directory regardless
            // of cwd.
            System.getProperty("jetta.dataDir")?.let { dataDir = Path.of(it) }

            // Same-JVM execution (REPL): no `.jtsf` round-trip, so register the live
            // compile-time space under the running name. It is authoritative, so the
            // fingerprint check does not apply.
            JitEnvRegistry.current()?.let { env ->
                SpaceRegistry.register(SpaceId.FromModule(programName), env.space)
                return
            }

            // Load the linker table for variable-head dispatch (`($f x)` with `$f` naming a user
            // function). Not gated on the manifest: compiled functions exist whether or not the
            // program has space facts. A missing `.jctx` is a no-op.
            JettaLinkRegistry.load(
                dataDir,
                programName,
                Thread.currentThread().contextClassLoader ?: JettaProgram::class.java.classLoader,
            )

            val manifestFile = dataDir.resolve("$programName.manifest.json")
            if (!manifestFile.exists()) {
                // No artifacts: run against an empty space. Not an error — most programs never
                // query the space. The fingerprint check below fires only for artifacts from a
                // different build.
                SpaceRegistry.register(SpaceId.FromModule(programName), SpaceImpl())
                return
            }

            val (entrySpace, manifest) = SpaceDirectorySerializer.loadWithManifest(dataDir, programName)

            // Artifacts found — verify they belong to this compiled program.
            if (expectedAtomCount != null && expectedContentHash != null &&
                (manifest.atomCount != expectedAtomCount || manifest.contentHash != expectedContentHash)
            ) {
                throw spaceMismatch(programName, expectedAtomCount, expectedContentHash, manifest)
            }

            SpaceRegistry.register(SpaceId.FromModule(programName), entrySpace)

            when (val ext = manifest.extension) {
                is ManifestExtension.DeepCopy -> {
                    ext.loadModules.forEach { mod ->
                        val moduleSpace = loadModuleSpace(mod.spaceId)
                            ?: throw IllegalStateException(
                                "module '${mod.spaceId}' is listed in $programName.manifest.json but its space " +
                                    "was found neither under '${dataDir.toAbsolutePath()}' nor among the modules " +
                                    "shipped with the compiler"
                            )
                        SpaceRegistry.register(SpaceId.FromModule(mod.spaceId), moduleSpace)
                    }
                }
                is ManifestExtension.Alias ->
                    TODO("Track 2F — alias-strategy runtime loading not yet implemented")
            }
        }

        /**
         * A module's space, from the program's artifact directory or else from the modules
         * shipped inside the compiler's jar (the standard library). Null when neither has it.
         * A module built alongside the program wins over a shipped one of the same name, as in
         * the compiler's interface resolution.
         */
        private fun loadModuleSpace(moduleName: String): SpaceImpl? =
            runCatching {
                SpaceDirectorySerializer.loadOrNull(ArtifactSource.Directory(dataDir), moduleName)
            }.getOrNull()
                ?: runCatching {
                    SpaceDirectorySerializer.loadOrNull(ArtifactSource.shipped(), moduleName)
                }.getOrNull()

        private fun spaceMismatch(
            programName: String,
            expectedCount: Int,
            expectedHash: String?,
            loaded: net.singularity.jetta.runtime.space.ManifestV2?,
        ): IllegalStateException {
            val found = if (loaded == null) {
                "no space artifacts were found under '${dataDir.toAbsolutePath()}'"
            } else {
                "the artifacts there hold ${loaded.atomCount} atoms (fingerprint ${loaded.contentHash})"
            }
            return IllegalStateException(
                "JeTTa space artifact mismatch for program '$programName': it was compiled " +
                    "expecting $expectedCount atoms (fingerprint ${expectedHash ?: "?"}), but $found. " +
                    "The .jtsf/.manifest.json are stale, from a different build, or absent — " +
                    "recompile with bin/jettac, or run from the -d output directory (or set -Djetta.dataDir)."
            )
        }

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
            val spaceObj = SpaceRegistry.getOrCreate(SpaceId.FromModule(resolveSpaceName(space)))
            // A `bind!` token in the pattern or template denotes the atom it names (hyperon
            // substitutes tokens at parse time; here it happens at run time). The space reference
            // is resolved by name instead.
            return matchIn(spaceObj, derefDeep(src), derefDeep(dst))
        }

        /**
         * Replace every `bind!`-registered token in [atom] with the atom it names, recursing into
         * sub-expressions. Free when no token is bound.
         */
        @JvmStatic
        fun derefDeep(atom: Atom): Atom {
            if (tokens.isEmpty()) return atom
            // Widened to Any for the same reason as [cellOf]: a `&`-name reaching a value position
            // is a bare String, even where the parameter is typed Atom.
            return when (val t: Any = atom) {
                is net.singularity.jetta.compiler.frontend.ir.Symbol -> tokens[t.name] ?: atom
                is String -> tokens[t] ?: atom
                is Expression -> {
                    var changed = false
                    val mapped = t.atoms.map { sub: Atom ->
                        val d = derefDeep(sub)
                        if (d !== sub) changed = true
                        d
                    }
                    if (changed) Expression(mapped) else atom
                }
                else -> atom
            }
        }

        /**
         * Shallow [derefDeep] for a single VALUE: a `&`-token reaching a value position is a bare
         * String (codegen's space-reference convention), a quoted one is a [Symbol]. Anything the
         * registry does not know is returned unchanged.
         */
        @JvmStatic
        fun deref(value: Any?): Any? {
            if (tokens.isEmpty()) return value
            return when (value) {
                is String -> tokens[value] ?: value
                is net.singularity.jetta.compiler.frontend.ir.Symbol -> tokens[value.name] ?: value
                else -> value
            }
        }

        /**
         * Resolve a space reference to its registry name. Direct call sites pass a String;
         * indirect ones pass the [Atom] a variable is bound to — a `Symbol` whose name is the
         * space name (`&self` → the running program's name; `&kb`/`&wuspace` → that literal).
         */
        private fun resolveSpaceName(space: Any?): String = when (space) {
            is String -> space
            is BoundAtom -> resolveSpaceName(space.atom)
            is net.singularity.jetta.compiler.frontend.ir.Symbol ->
                if (space.name == "&self") currentSpaceName ?: space.name else space.name
            else -> currentSpaceName ?: ""
        }

        private fun matchIn(space: net.singularity.jetta.runtime.space.Space, src: Atom, dst: Atom): List<Atom> {
            return when (src) {
                is Expression -> space.match(src, dst)
                is Variable -> space.getAtoms().map { atom ->
                    Matcher.setBinding(src.name, atom) // upward propagation, mirroring SpaceImpl.match
                    BoundAtom(substituteVar(dst, src.name, atom), mutableMapOf(src.name to atom))
                }
                else -> emptyList()
            }
        }

        /** Replace every occurrence of the variable named [name] in [template] with [value]. */
        private fun substituteVar(template: Atom, name: String, value: Atom): Atom = when (template) {
            is Variable -> if (template.name == name) value else template
            is Expression -> Expression(template.atoms.map { substituteVar(it, name, value) })
            else -> template
        }

        /** The unit atom `()` — hyperon's return value for the side-effecting space ops. */
        internal val UNIT_ATOM: Atom = Expression(emptyList())

        /**
         * `nop` — evaluate [value] for its effect and discard it, returning the unit atom `()`.
         * The argument is reduced at the call site, so `(nop (change-state! …))` runs the
         * mutation.
         */
        @Suppress("UNUSED_PARAMETER")
        @JvmStatic
        fun nop(value: Any?): Atom = UNIT_ATOM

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
            SpaceRegistry.getOrCreate(SpaceId.FromModule(resolveSpaceName(space)))
                .add(resolved as? Expression ?: Expression(listOf(resolved)))
            return UNIT_ATOM
        }

        /** `remove-atom` — remove the first atom structurally equal to [atom] from [space]. */
        @JvmStatic
        fun `remove-atom`(space: Any?, atom: Atom): Atom {
            val resolved = Matcher.resolveDeep(atom)
            SpaceRegistry.getOrCreate(SpaceId.FromModule(resolveSpaceName(space)))
                .remove(resolved as? Expression ?: Expression(listOf(resolved)))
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
            if (name == currentSpaceName && target is SpaceImpl) return target.getOwnVisibleAtoms(currentWatermark)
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
         * The module's space is registered at [init] from the manifest, or loaded on demand.
         * Import is idempotent per (space, module), as hyperon loads a module into a space once.
         * [module] is the unreduced module Symbol. Returns the unit atom `()`.
         */
        @JvmStatic
        fun `import!`(space: Any?, module: Atom): Atom {
            val spaceName = resolveSpaceName(space)
            val moduleName = when (val m = if (module is BoundAtom) module.atom else module) {
                is Symbol -> m.name
                is Grounded<*> -> m.value.toString()
                else -> m.toString()
            }
            val done = importedModules.getOrPut(spaceName) { java.util.concurrent.ConcurrentHashMap.newKeySet() }
            if (!done.add(moduleName)) return UNIT_ATOM

            val source = SpaceRegistry.get(SpaceId.FromModule(moduleName))
                ?: loadModuleSpace(moduleName)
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
        fun matchReduce(space: Any?, src: Atom, dst: Atom): List<Atom> =
            match(space, src, dst).map { reduceGrounded(it) }

        /**
         * `matchReduceDeep` — like [matchReduce], but each result goes through the FULL
         * evaluator (space rules, special forms, multi-rule union) before the grounded-op pass.
         * Used when the template is a bare variable, which may bind a rule body that hyperon
         * evaluates: `(match &self (= (h 2) $x) $x)` answers the body's value, not the term.
         * Reduction runs in the current program's space; the queried space only supplies the atom.
         */
        @JvmStatic
        fun matchReduceDeep(space: Any?, src: Atom, dst: Atom): List<Atom> {
            val here = currentSpaceName ?: ""
            return match(space, src, dst).flatMap { result ->
                JettaCallSite.reduceBag(here, if (result is BoundAtom) result.atom else result)
                    .map { reduceGrounded(it) }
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
            val here = currentSpaceName ?: ""
            return match(space, src, dst).flatMap { result ->
                JettaCallSite.reduceTemplateBag(here, if (result is BoundAtom) result.atom else result)
            }
        }

        /**
         * `__force` — evaluate a term a meta-typed parameter received unevaluated, where the body
         * needs its value. `FunctionRewriter.holdMetaParams` wraps each value-position occurrence
         * of such a parameter in this call. Multivalued: every answer of the term's bag.
         */
        @JvmStatic
        fun __force(atom: Atom): List<Atom> {
            val term = if (atom is BoundAtom) atom.atom else atom
            if (term !is Expression) return listOf(term)
            return JettaCallSite.reduceTemplateBag(currentSpaceName ?: "", term).map { answer ->
                val value = if (answer is BoundAtom) answer.atom else answer
                // The same eval-time BadArgType check a compiled data constructor makes.
                if (value is Expression) typeCheckInert(value) else value
            }
        }

        /**
         * `__reduce` — the bag of a call whose head has no compiled definition, only rules that
         * reach the space at run time (`!(add-atom &self (= (g $x $y) (+ $x $y)))`, then `(g 3 4)`).
         * `FunctionRewriter` emits it around such a call; the arguments arrive evaluated, and the
         * rules the space holds now answer. With none, the term is its own normal form.
         */
        @JvmStatic
        fun __reduce(atom: Atom): List<Atom> = JettaCallSite.reduceRuntimeRuleCall(currentSpaceName ?: "", atom)

        /**
         * Reduce a fully-substituted grounded-operator expression to its value: nested
         * sub-expressions first (`(- 8 (/ 4 6.4))`), then the head operator via [GroundedOps].
         * A non-operator head, wrong arity, or a non-numeric operand leaves it inert, matching
         * hyperon's "unreduced unless computable" rule.
         */
        private fun reduceGrounded(atom: Atom): Atom {
            val inner = if (atom is BoundAtom) atom.atom else atom
            if (inner !is Expression || inner.atoms.isEmpty()) return atom
            // Applicative order: reduce the arguments whatever the head is — hyperon answers
            // `(ln 4)` for `(ln (+ 2 2))`.
            val reduced = inner.atoms.map { reduceGrounded(it) }
            if (reduced.size == 3) {
                val op = when (val h = reduced[0]) {
                    is Symbol -> h.name
                    is net.singularity.jetta.compiler.frontend.ir.Special -> h.value
                    else -> null
                }
                // null means "not computable": fall through to the rebuilt term.
                if (op != null) GroundedOps.apply(op, reduced[1], reduced[2])?.let { return it }
            }
            // Nothing computed: keep the original atom (with its BoundAtom envelope) when no
            // argument changed.
            return if (reduced == inner.atoms) atom else Expression(reduced)
        }

        /**
         * `is-var` — True when [atom] is syntactically a variable (an unbound `$x`). Its
         * argument is unreduced (Atom param), so a variable arrives as a [Variable] rather
         * than its binding. Returns the boolean symbols hyperon uses.
         */
        @JvmStatic
        fun `is-var`(atom: Atom): Atom =
            if ((if (atom is BoundAtom) atom.atom else atom) is Variable) Symbol("True") else Symbol("False")

        /**
         * `car-atom` — the first element of a non-empty expression, e.g.
         * `(car-atom (a b c))` → `a`. An empty expression or a non-expression argument is an
         * error (hyperon returns an `(Error … )` atom), which we surface the same way.
         */
        @JvmStatic
        fun `car-atom`(atom: Atom): Atom {
            val e = if (atom is BoundAtom) atom.atom else atom
            return if (e is Expression && e.atoms.isNotEmpty()) e.atoms[0]
            else Expression(Symbol("Error"), atom, Symbol("car-atom expects a non-empty expression"))
        }

        /**
         * `cdr-atom` — the tail (all but the first element) of a non-empty expression, e.g.
         * `(cdr-atom (a b c))` → `(b c)`. Empty / non-expression argument is an error, as above.
         */
        @JvmStatic
        fun `cdr-atom`(atom: Atom): Atom {
            val e = if (atom is BoundAtom) atom.atom else atom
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
            val e = if (atom is BoundAtom) atom.atom else atom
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
            val h = if (head is BoundAtom) head.atom else head
            val t = if (tail is BoundAtom) tail.atom else tail
            return if (t is Expression) Expression(atoms = listOf(h) + t.atoms)
            else Expression(Symbol("Error"), tail, Symbol("cons-atom expects an expression as its second argument"))
        }

        // ---- Documentation: get-doc / help! ------------------------------------------------
        // `@doc` and `:` forms reach the running "self" space as ordinary facts (see
        // FunctionRewriter's TYPE/ANNOTATION branches). get-doc queries them and assembles the
        // `@doc-formal` structure hyperon's reference suite expects; help! prints it.

        private val UNDEF = Symbol("%Undefined%")
        private val EMPTY = Symbol("Empty")

        /**
         * The atoms of the running program's space (`&self`), clipped to [currentWatermark]: a run
         * sees only the facts declared above it in source order. A negative watermark means see
         * everything.
         */
        private fun selfAtoms(): List<Atom> {
            val space = SpaceRegistry.getOrCreate(SpaceId.FromModule(currentSpaceName ?: ""))
            val all = space.getAtoms()
            val wm = currentWatermark
            if (wm < 0) return all
            // Own atoms come first in `getAtoms()`; only they are ordered by the watermark, and a
            // run-time `add-atom` stays visible (SpaceImpl.isVisible). What is read through an
            // import follows them, visible as the import made it.
            if (space !is SpaceImpl) return if (wm >= all.size) all else all.subList(0, wm)
            val own = space.getOwnAtoms().size
            return all.filterIndexed { i, _ -> i >= own || space.isVisible(i, wm) }
        }

        /** `(@ tag …)` — an annotation Expression whose tag Symbol is [tag]. */
        private fun isAnn(a: Atom, tag: String): Boolean =
            a is Expression && a.atoms.size >= 2 &&
                (a.atoms[0] as? Special)?.value == Predefined.ANNOTATION &&
                (a.atoms[1] as? Symbol)?.name == tag

        /** `(: subject T)` — a type fact declaring the type of [subject]. */
        private fun isTypeFact(a: Atom, subject: Atom): Boolean =
            a is Expression && a.atoms.size >= 3 &&
                (a.atoms[0] as? Special)?.value == Predefined.TYPE &&
                a.atoms[1] == subject

        /** Build `(@ tag rest…)`. */
        private fun ann(tag: String, vararg rest: Atom): Expression =
            Expression(atoms = listOf(Special(Predefined.ANNOTATION), Symbol(tag)) + rest)

        /**
         * `get-doc <atom>` — return the `@doc-formal` documentation structure for [atom], or the
         * symbol `Empty` if it is undocumented. The argument is unreduced (`Atom` meta-type).
         *
         * `@kind` is `function` when the `@doc` body carries an `@params` clause, else `atom`.
         * Type slots come from the `:` fact for the subject; when there is none they are the
         * symbol `%Undefined%`.
         */
        @JvmStatic
        fun `get-doc`(atom: Atom): Atom {
            val subject = if (atom is BoundAtom) atom.atom else atom
            val atoms = selfAtoms()
            val doc = atoms.firstOrNull {
                isAnn(it, "doc") && (it as Expression).atoms.getOrNull(2) == subject
            } as? Expression ?: return EMPTY
            val body = doc.atoms.drop(3)
            val declType: Atom? = (atoms.firstOrNull { isTypeFact(it, subject) } as? Expression)
                ?.atoms?.getOrNull(2)
            return if (body.any { isAnn(it, "params") }) buildFunctionDoc(subject, declType, body)
            else buildAtomDoc(subject, declType, body)
        }

        /**
         * Function-kind doc. Splits an arrow `(-> A … R)` from the `:` fact into per-parameter
         * arg types + a return type; when no arrow type is known every slot is `%Undefined%`.
         * The `@desc` clause and each `@param`/`@return` description string are reused verbatim
         * from the input so structural (`Grounded<String>`) equality holds.
         */
        private fun buildFunctionDoc(item: Atom, declType: Atom?, body: List<Atom>): Atom {
            val arrow = declType as? Expression
            val isArrow = arrow != null && (arrow.atoms.getOrNull(0) as? Special)?.value == Predefined.ARROW
            val argTypes: List<Atom> = if (isArrow) arrow!!.atoms.subList(1, arrow.atoms.size - 1) else emptyList()
            val retType: Atom = if (isArrow) arrow!!.atoms.last() else UNDEF

            val descClause = body.firstOrNull { isAnn(it, "desc") }
            val inputParams = ((body.firstOrNull { isAnn(it, "params") } as? Expression)
                ?.atoms?.getOrNull(2) as? Expression)?.atoms ?: emptyList()
            val outParams = inputParams.mapIndexed { i, p ->
                val pdesc = (p as? Expression)?.atoms?.getOrNull(2) ?: UNDEF
                ann("param", ann("type", if (isArrow) (argTypes.getOrNull(i) ?: UNDEF) else UNDEF), ann("desc", pdesc))
            }
            val rd = (body.firstOrNull { isAnn(it, "return") } as? Expression)?.atoms?.getOrNull(2) ?: UNDEF

            val slots = mutableListOf<Atom>()
            slots += ann("item", item)
            slots += ann("kind", Symbol("function"))
            slots += ann("type", declType ?: UNDEF)
            if (descClause != null) slots += descClause
            slots += ann("params", Expression(atoms = outParams))
            slots += ann("return", ann("type", retType), ann("desc", rd))
            return Expression(atoms = listOf(Special(Predefined.ANNOTATION), Symbol("doc-formal")) + slots)
        }

        /** Atom-kind doc: `(@ doc-formal (@ item X) (@ kind atom) (@ type T) <@desc from body>)`. */
        private fun buildAtomDoc(item: Atom, declType: Atom?, body: List<Atom>): Atom {
            val slots = mutableListOf<Atom>()
            slots += ann("item", item)
            slots += ann("kind", Symbol("atom"))
            slots += ann("type", declType ?: UNDEF)
            body.firstOrNull { isAnn(it, "desc") }?.let { slots += it }
            return Expression(atoms = listOf(Special(Predefined.ANNOTATION), Symbol("doc-formal")) + slots)
        }

        /**
         * `help! <atom>` — print [atom]'s documentation in a human-readable form (a minimal
         * formatter; the reference does not assert the output). Returns the unit atom.
         */
        @JvmStatic
        fun `help!`(atom: Atom): Atom {
            val subject = if (atom is BoundAtom) atom.atom else atom
            val doc = `get-doc`(subject)
            if (doc == EMPTY) {
                kotlin.io.println("Atom $subject: %Undefined% No documentation")
                return UNIT_ATOM
            }
            val slots = (doc as Expression).atoms.drop(2)
            fun slot(tag: String): Atom? =
                (slots.firstOrNull { isAnn(it, tag) } as? Expression)?.atoms?.getOrNull(2)
            val kind = (slot("kind") as? Symbol)?.name ?: "atom"
            val type = slot("type")
            val desc = slot("desc")
            val header = if (kind == "function") "Function" else "Atom"
            kotlin.io.println("$header $subject: $type $desc")
            if (kind == "function") {
                val params = (slot("params") as? Expression)?.atoms ?: emptyList()
                if (params.isNotEmpty()) {
                    kotlin.io.println("Parameters:")
                    params.forEach { p ->
                        val pe = p as? Expression
                        val pType = (pe?.atoms?.getOrNull(2) as? Expression)?.atoms?.getOrNull(2)
                        val pDesc = (pe?.atoms?.getOrNull(3) as? Expression)?.atoms?.getOrNull(2)
                        kotlin.io.println("  $pType $pDesc")
                    }
                }
                val ret = slots.firstOrNull { isAnn(it, "return") } as? Expression
                if (ret != null) kotlin.io.println("Return: ${ret.atoms.getOrNull(2)} ${(ret.atoms.getOrNull(3) as? Expression)?.atoms?.getOrNull(2)}")
            }
            return UNIT_ATOM
        }

        /**
         * `get-type <atom>` — the inferred MeTTa types of [atom] as a bag; empty when ill-typed.
         * The argument is unreduced (`Atom` meta-type), so `(+ 5 "4")` is type-checked, not
         * evaluated. Non-deterministic like the reference's; see [TypeEngine.inferTypes].
         */
        @JvmStatic
        fun `get-type`(atom: Atom): List<Atom> =
            // A `bind!` token denotes the atom it names, so `(get-type &state-token)` asks about
            // the state, not about an undeclared symbol.
            TypeEngine.inferTypes(derefDeep(atom), selfAtoms())

        /**
         * `for-each-in-atom <expression> <function>` — apply [func] to every element of
         * [expr] for its effect, answering the unit atom `()`. Grounded for programs without
         * the stdlib, which defines it in MeTTa. Each application is built as a term and
         * JIT-evaluated, so a name like `println!` reaches its method.
         */
        @JvmStatic
        fun `for-each-in-atom`(expr: Atom, func: Atom): Atom {
            val items = (derefDeep(if (expr is BoundAtom) expr.atom else expr) as? Expression)?.atoms
                ?: return UNIT_ATOM
            val head = if (func is BoundAtom) func.atom else func
            for (item in items) {
                net.singularity.jetta.runtime.functions.JettaJit.eval(
                    Expression(atoms = listOf(head, item))
                )
            }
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
            val left = Matcher.resolveDeep(if (a is BoundAtom) a.atom else a)
            val right = Matcher.resolveDeep(if (b is BoundAtom) b.atom else b)
            return Symbol(if (Assertions.alphaEquivalent(left, right)) "True" else "False")
        }

        /**
         * `get-type-space <space> <atom>` — `get-type` against a named space, resolved through
         * [resolveSpaceName]. Unlike [selfAtoms] the run watermark does not apply: ordering is a
         * property of the running module, and a named space is read whole.
         */
        @JvmStatic
        fun `get-type-space`(space: Any?, atom: Atom): List<Atom> {
            val atoms = SpaceRegistry.getOrCreate(SpaceId.FromModule(resolveSpaceName(space))).getAtoms()
            val t = TypeEngine.inferType(derefDeep(atom), atoms)
            return if (t == null) emptyList() else listOf(t)
        }

        /**
         * Eval-time type check for a user-function application. [callExpr] is the `(f arg…)` the
         * generated prologue rebuilt via [JettaCallSite.nonReduced]. Returns
         * `(Error <callExpr> (BadArgType pos expected actual))` when an argument does not match
         * `f`'s declared arrow, or `null` when it is well-typed, gradually typed, or `f` has no
         * arrow `:` fact — then the caller proceeds to clause reduction.
         */
        @JvmStatic
        fun typeCheckError(callExpr: Atom): Atom? {
            // Check the DEREFERENCED form (a `bind!` token has the type of the atom it names) but
            // report the original: hyperon's error term echoes the expression as written.
            val err = TypeEngine.checkApp(derefDeep(callExpr), selfAtoms()) ?: return null
            return TypeEngine.errorExpr(callExpr, err)
        }

        /**
         * Eval-time type check for an inert application — a term with no `=` rule and so no
         * [typeCheckError] prologue, like the data constructor `Cons` in `(Cons S (Cons Z Nil))`.
         * Returns the `(Error …)` term when mistyped, else [expr]. Typed `Expression` →
         * `Expression` so the caller's stack value keeps its type without a cast; both outcomes
         * are Expressions.
         */
        @JvmStatic
        fun typeCheckInert(expr: Expression): Expression =
            typeCheckError(expr) as? Expression ?: expr

        /**
         * `letMatch <pattern> <value> <body>` — the runtime of MeTTa's pattern-`let`
         * (`(let (List $t) VALUE BODY)`), lowered by `LetRewriter`. [pattern] is the LHS
         * unreduced data (`(List $t)`), [value] the evaluated RHS (a result bag `List`, or a
         * single result), and [body] a lambda over the pattern's variables in document order.
         *
         * For each result, the pattern is unified against it ([TypeEngine.unify]); on success the
         * pattern variables' bindings are read back ([TypeEngine.resolve]) and passed positionally
         * to [body], whose results are spliced into the output bag. A result that fails to unify
         * contributes nothing (an empty branch, as in `match`). Multivalued (returns a `List`) so
         * it composes with `assertEqual`'s bag semantics.
         */
        @JvmStatic
        fun letMatch(pattern: Atom, value: Any?, body: JettaFunction): List<Atom> {
            val pat = if (pattern is BoundAtom) pattern.atom else pattern
            val varNames = LinkedHashSet<String>()
            collectVarNames(pat, varNames)
            val vars = varNames.toList()

            val results: List<Any?> = when (val v = if (value is BoundAtom) value.atom else value) {
                is List<*> -> v
                null -> emptyList()
                else -> listOf(v)
            }
            val out = ArrayList<Atom>()
            for (raw in results) {
                val elem = (if (raw is BoundAtom) raw.atom else raw) as? Atom ?: continue
                val s = HashMap<String, Atom>()
                if (!TypeEngine.unify(pat, elem, s)) continue
                val args = Array<Any?>(vars.size) { i -> TypeEngine.resolve(Variable(vars[i]), s) }
                when (val res = body.apply(args)) {
                    is List<*> -> res.forEach { it?.let { a -> out.add(a as Atom) } }
                    is Atom -> out.add(res)
                    null -> {}
                    else -> out.add(Grounded(res))
                }
            }
            return out
        }

        /**
         * `unifyMatch <names> <a> <b> <then> <else>` — the runtime of minimal MeTTa's
         * `(unify $a $b $then $else)`, lowered by `FunctionRewriter`. [a] and [b] arrive as
         * unreduced data (meta-type `Atom`, as in hyperon) and are unified symmetrically —
         * either side may be the pattern. On success the bindings are passed positionally to
         * [thenBranch]; on failure the 0-arg [elseBranch] is applied. Branches are lambdas so
         * only the taken one is evaluated.
         *
         * [names] carries [thenBranch]'s parameter names as an `Expression` of `Symbol`s, in
         * parameter order. They cannot be collected from [a]/[b] (as [letMatch] does): an
         * in-scope variable is emitted as its value, which may itself contain variables. Symbols,
         * not Variables, so a name matching an enclosing slot is not replaced by its value.
         */
        @JvmStatic
        fun unifyMatch(
            names: Atom,
            a: Atom,
            b: Atom,
            thenBranch: JettaFunction,
            elseBranch: JettaFunction,
        ): List<Atom> {
            val left = if (a is BoundAtom) a.atom else a
            val right = if (b is BoundAtom) b.atom else b
            val s = HashMap<String, Atom>()
            if (!TypeEngine.unify(left, right, s)) return branchResult(elseBranch.apply(emptyArray()))
            val params = (if (names is BoundAtom) names.atom else names).let { n ->
                (n as? Expression)?.atoms?.mapNotNull { (it as? Symbol)?.name } ?: emptyList()
            }
            val args = Array<Any?>(params.size) { i -> TypeEngine.resolve(Variable(params[i]), s) }
            val results = branchResult(thenBranch.apply(args))
            // A binding of a variable that is not a branch parameter (carried in by a value, as in
            // `(let (a b) $x $x)` over `$x = ($a b)`) is applied to the result, as the reference
            // does: that answers `(a b)`, not `($a b)`.
            if (s.keys.all { it in params }) return results
            return results.map { if (it is Grounded<*>) it else TypeEngine.resolve(if (it is BoundAtom) it.atom else it, s) }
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
            collectVarNames(if (ignore is BoundAtom) ignore.atom else ignore, keep)
            val renamed = HashMap<String, Variable>()
            fun go(a: Atom): Atom = when (a) {
                is Variable ->
                    if (a.name in keep) a
                    else renamed.getOrPut(a.name) { Variable("${a.name}#${sealCounter.incrementAndGet()}") }
                is Expression -> Expression(a.atoms.map { go(it) })
                else -> a
            }
            return go(if (atom is BoundAtom) atom.atom else atom)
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
            val v = if (variable is BoundAtom) variable.atom else variable
            val name = (v as? Variable)?.name ?: return template
            return substituteVar(
                if (template is BoundAtom) template.atom else template,
                name,
                if (value is BoundAtom) value.atom else value,
            )
        }

        /**
         * Coerce a value being materialised INTO quoted data to an [Atom]. Called from
         * `emitQuote`'s variable arm for a slot whose static type is `Any`, i.e. whose JVM
         * type is `Object` and whose contents the compiler cannot narrow.
         *
         * A `String` here is codegen's space/token convention: a `&`-name in a value position is
         * lowered to its bare String, while in quoted data it is a `Symbol` (see [deref]). So it
         * becomes a `Symbol`, the form every space-taking builtin accepts. A genuine MeTTa string
         * never reaches this arm: it is already boxed as `Grounded` or an Atom.
         */
        @JvmStatic
        fun asQuotedAtom(value: Any?): Atom = when (value) {
            is BoundAtom -> asQuotedAtom(value.atom)
            is Atom -> value
            is String -> Symbol(value)
            null -> UNIT_ATOM
            else -> Grounded(value)
        }

        /**
         * `context-space` — the space of the current evaluation, which the stdlib threads into
         * `metta` / `get-type-space` / `add-atom`. Answers the running program's name rather than
         * the late-binding `&self`, so the result names the space current when it was called.
         */
        @JvmStatic
        fun `context-space`(): Atom = Symbol(currentSpaceName ?: "&self")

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
            fun bare(x: Atom): Atom = if (x is BoundAtom) x.atom else x
            val elements = (bare(list) as? Expression)?.atoms ?: return listOf(bare(init))
            val aName = (bare(a) as? Variable)?.name ?: return listOf(bare(init))
            val bName = (bare(b) as? Variable)?.name ?: return listOf(bare(init))
            val template = bare(op)

            var accumulators = listOf(bare(init))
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
        fun `get-metatype`(atom: Atom): Atom = when (if (atom is BoundAtom) atom.atom else atom) {
            is Variable -> Symbol("Variable")
            is Expression, is ArrowType -> Symbol("Expression")
            is Grounded<*> -> Symbol("Grounded")
            else -> Symbol("Symbol")
        }

        /**
         * `ifEqual <a> <b> <then> <else>` — the runtime of minimal MeTTa's
         * `(if-equal $a $b $then $else)`, lowered by `FunctionRewriter`. Like [unifyMatch] the
         * atoms arrive unreduced and only the taken branch lambda is evaluated.
         *
         * The comparison is structural equality, not unification, as in hyperon: a variable binds
         * nothing. Bound variables are substituted first.
         */
        @JvmStatic
        fun ifEqual(a: Atom, b: Atom, thenBranch: JettaFunction, elseBranch: JettaFunction): List<Atom> {
            val left = Matcher.resolveDeep(if (a is BoundAtom) a.atom else a)
            val right = Matcher.resolveDeep(if (b is BoundAtom) b.atom else b)
            val taken = if (left == right) thenBranch else elseBranch
            return branchResult(taken.apply(emptyArray()))
        }

        /** Normalise a branch lambda's result to the `List<Atom>` bag every JeTTa result is shaped as. */
        private fun branchResult(res: Any?): List<Atom> = when (res) {
            is List<*> -> res.mapNotNull { it as? Atom }
            is Atom -> listOf(res)
            null -> emptyList()
            else -> listOf(Grounded(res))
        }

        /** Collect the variable names in [a] in document order (deduplicated by [out]'s type). */
        private fun collectVarNames(a: Atom, out: MutableSet<String>) {
            when (a) {
                is Variable -> out.add(a.name)
                is Expression -> a.atoms.forEach { collectVarNames(it, out) }
                else -> {}
            }
        }

        /**
         * Truthiness of a reduced condition value used where a boolean is required — a
         * predicate call or nested `if` in a condition position (`(if (is-var $x) …)`).
         * hyperon's booleans are the symbols `True`/`False`; a grounded `Boolean` is also
         * accepted. Anything else is false (so a non-matching / empty condition is falsey).
         */
        @JvmStatic
        fun isTruthy(value: Any?): Boolean {
            val v = if (value is BoundAtom) value.atom else value
            return when (v) {
                is Boolean -> v
                is Symbol -> v.name == "True"
                is Grounded<*> -> v.value == true
                // A multivalued call in a boolean slot yields a bag. A one-element bag is that
                // element; an empty bag is false, and so is a branching one, since a compiled
                // boolean condition cannot fork the `if`.
                is List<*> -> v.size == 1 && isTruthy(v[0])
                else -> false
            }
        }

        // --- mutable state (hyperon `new-state`/`get-state`/`change-state!` + `bind!`) ------
        //
        // A state is a mutable [StateCell] wrapped in a Grounded atom. `bind!` names it via a
        // token in [tokens]; `get-state`/`change-state!` accept either that token (a Symbol,
        // resolved through the registry) or the state atom directly. The value arguments are
        // stored as data (ATOM params suppress reduction), matching hyperon.

        /** `new-state` — create a fresh mutable cell holding [value]. */
        @JvmStatic
        fun `new-state`(value: Atom): Atom = Grounded(StateCell(value))

        /**
         * `bind!` — bind [token] (a Symbol name) to [value] in the token registry. [value] is
         * reduced at the call site (ANY param), so `(bind! s (new-state x))` stores the cell.
         */
        @JvmStatic
        fun `bind!`(token: Atom, value: Any?): Atom {
            val name = (token as? Symbol)?.name ?: token.toString()
            tokens[name] = (if (value is BoundAtom) value.atom else value) as Atom
            return UNIT_ATOM
        }

        /** `get-state` — the current value of the state [token] refers to (or is). */
        @JvmStatic
        fun `get-state`(token: Atom): Atom =
            cellOf(token)?.value ?: nonReducedState("get-state", token)

        /**
         * `change-state!` — set the state's value to [newValue]; returns the state atom.
         *
         * A state is typed by its content (`(StateMonad T)`), and, as in hyperon, a write of a
         * different type answers `(Error (change-state! …) (BadArgType 2 T <new type>))` and
         * leaves the cell unchanged. Untyped content is `%Undefined%`, which unifies with
         * anything.
         */
        @JvmStatic
        fun `change-state!`(token: Atom, newValue: Any?): Atom {
            val cell = cellOf(token) ?: return nonReducedState("change-state!", token)
            val value = asAtom(newValue)
            val state: Atom = Grounded(cell)
            val callExpr = Expression(listOf(Symbol("change-state!"), state, value))
            TypeEngine.checkApp(callExpr, selfAtoms())?.let { return TypeEngine.errorExpr(callExpr, it) }
            cell.value = value
            return state
        }

        /** Coerce a runtime value to an [Atom]: unwrap a [BoundAtom], box a raw primitive. */
        private fun asAtom(value: Any?): Atom = when (value) {
            is BoundAtom -> asAtom(value.atom)
            is Atom -> value
            else -> Grounded(value)
        }

        /** Resolve a state token/atom to its [StateCell]: a bound Symbol via [tokens], or a state atom directly. */
        private fun cellOf(token: Atom): StateCell? {
            // Widen to Any: a `&`-prefixed token is lowered to its bare String name, so the
            // runtime value can be a String even though the parameter is typed Atom.
            val resolved: Any? = when (val t: Any = token) {
                is Symbol -> tokens[t.name] ?: t
                is BoundAtom -> t.atom
                is String -> tokens[t]
                else -> t
            }
            ((resolved as? Grounded<*>)?.value as? StateCell)?.let { return it }
            // The state may be addressed by an expression a `=` rule rewrites to it, a rule
            // installed at run time (`(add-atom &self (= (status (Goal $g)) <state>))`), so the
            // argument arrives inert. Reduce it against the live space and retry.
            if (resolved is Expression && resolved.atoms.isNotEmpty()) {
                val reduced = JettaCallSite.reduce(currentSpaceName ?: "", resolved)
                if (reduced !== resolved) return (reduced as? Grounded<*>)?.value as? StateCell
            }
            return null
        }

        private fun nonReducedState(op: String, token: Any?): Atom {
            // `token` may be a bare String (a `&`-name with no state cell); the Expression needs
            // an Atom: a String is a symbol name, anything else is wrapped grounded.
            val tokenAtom: Atom = when (token) {
                is Atom -> token
                is String -> Symbol(token)
                else -> Grounded(token)
            }
            return Expression(listOf(Symbol(op), tokenAtom))
        }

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
        ): List<Atom> =
            SpaceRegistry.getOrCreate(SpaceId.FromModule(spaceName)).match(src, dst).flatMap { substituted ->
                val unwrapped = if (substituted is BoundAtom) {
                    Matcher.installBindings(substituted.bindings)
                    substituted.atom
                } else substituted
                @Suppress("UNCHECKED_CAST")
                templateFn.apply(arrayOf<Any?>(unwrapped)) as List<Atom>
            }
    }
}
