package net.singularity.jetta.runtime.space

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.logger.Logger
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.Matcher
import net.singularity.jetta.runtime.space.atoms.SAtom
import net.singularity.jetta.runtime.space.atoms.toAtom
import net.singularity.jetta.runtime.space.atoms.toSAtom

/** One delegated space and its index for a given pattern — see [SpaceImpl.delegateQueries]. */
internal class DelegateQuery(val space: SpaceImpl, val indexer: IndexerImpl)

class SpaceImpl : Space {
    private val store = mutableListOf<Expression>()
    // Spaces this one reads THROUGH — what `import!` records instead of copying a module in.
    // Each keeps its own store, trie and indexers; a query fans out and each answers from its own index.
    private val delegates = mutableListOf<SpaceImpl>()
    // Keyed by [PatternKey], not the pattern Expression: `Variable` equality is identity-only, so
    // structurally equal patterns with variables would never share an index otherwise.
    private val indexers = mutableMapOf<PatternKey, IndexerImpl>()
    // Structural index over the whole store, maintained incrementally: candidate retrieval for a
    // lazily indexed pattern is an O(query) trie walk instead of an O(store) scan.
    private val disc = DiscriminationTrie()
    private val logger = Logger.getLogger(SpaceImpl::class.java)

    /**
     * When true, match() wraps results in BoundAtom carrying per-result
     * binding snapshots (stack foliation). Required for per-call binding
     * semantics in the compiled pipeline.
     */
    var enablePerCallBindings: Boolean = true

    /**
     * How many of [store]'s atoms are the program's static facts (the ones the ordered-top-level
     * watermark ranks), or -1 until the first watermark is set. Atoms past it were added at run
     * time (`add-atom`) and are visible regardless of the watermark: the watermark hides facts
     * written below the running `!`-form, not facts a run has created.
     */
    private var staticCount = -1

    /** Record the static prefix; idempotent. Called by `set-watermark!`, before any run it guards. */
    fun sealStaticPrefix() {
        if (staticCount < 0) staticCount = store.size
    }

    /** Whether the atom at [storeIndex] is visible to a run at watermark [wm] (-1 = everything). */
    fun isVisible(storeIndex: Int, wm: Int): Boolean =
        wm < 0 || storeIndex < wm || (staticCount in 0..storeIndex)

    /** This space's own atoms that a run at watermark [wm] may see, in store order. */
    fun getOwnVisibleAtoms(wm: Int): List<Expression> =
        if (wm < 0) store.toList() else store.filterIndexed { i, _ -> isVisible(i, wm) }

    override fun add(expression: Expression) {
        // A new atom in a space that is read through can let it answer a pattern its readers'
        // cached plans ruled out. Only a delegated space invalidates; adding to one's own is free.
        if (delegatedTo) delegationEpoch++
        val storeIndex = store.size
        store.add(expression)
        disc.insert(expression, storeIndex)
        // Fold the new atom into every cached indexer (lazy and pre-compiled alike) instead of
        // invalidating, so a `match` right after an `add-atom` sees it without a store rescan.
        indexers.values.forEach { it.indexOne(this, expression, storeIndex) }
    }

    /**
     * Remove the first structurally equal stored atom (Expression.equals ignores id/type).
     * Removal shifts every later store position, so the trie and the packed indexers, which
     * reference store positions, are rebuilt; `remove-atom` is rare enough for that.
     */
    override fun remove(expression: Expression): Boolean {
        val idx = store.indexOfFirst { it == expression }
        if (idx < 0) return false
        if (delegatedTo) delegationEpoch++
        store.removeAt(idx)
        if (idx < staticCount) staticCount--
        disc.clear()
        store.forEachIndexed { i, atom -> disc.insert(atom, i) }
        indexers.values.forEach { it.index(this, it.pattern) }
        return true
    }

    override fun getAtoms(): List<Expression> {
        val read = delegateClosure()
        if (read.isEmpty()) return store.toList()
        // Own atoms first: `:`-declaration lookup takes the first fact for a subject, so a
        // program's own declaration overrides its library's.
        val out = ArrayList<Expression>(store.size + read.sumOf { it.store.size })
        out.addAll(store)
        read.forEach { out.addAll(it.store) }
        return out
    }

    override fun getOwnAtoms(): List<Expression> = store.toList()

    override fun addDelegate(space: Space) {
        require(space is SpaceImpl) { "Delegation is between SpaceImpl instances" }
        if (space === this || delegates.any { it === space }) return
        delegates.add(space)
        space.delegatedTo = true
        // Every space delegating (transitively) to this one now reads more; one global counter
        // invalidates all cached closures instead of tracking back-edges.
        delegationEpoch++
    }

    /**
     * Every space reachable through [delegates], transitively, without this one.
     *
     * Identity-deduplicated (a diamond A→B,C→D reads D once) and cycle-safe. Cached against
     * [delegationEpoch]; a space with no delegates never allocates.
     */
    private fun delegateClosure(): List<SpaceImpl> {
        if (delegates.isEmpty()) return emptyList()
        if (closureEpoch == delegationEpoch) return closure
        val seen = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<SpaceImpl, Boolean>())
        seen.add(this)
        val out = ArrayList<SpaceImpl>()
        val queue = ArrayDeque(delegates)
        while (queue.isNotEmpty()) {
            val next = queue.removeFirst()
            if (!seen.add(next)) continue
            out.add(next)
            queue.addAll(next.delegates)
        }
        closure = out
        closureEpoch = delegationEpoch
        return out
    }

    private var closureEpoch: Long = -1
    private var closure: List<SpaceImpl> = emptyList()

    /** Is some space reading THROUGH this one? Then a change here invalidates query plans. */
    private var delegatedTo: Boolean = false

    override fun mkIndex(patterns: List<Expression>) {
        patterns.forEach { pattern ->
            val indexer = IndexerImpl(pattern)
            indexer.index(this, pattern)
            indexers[PatternKey(pattern)] = indexer
        }
    }

    /** Register a pre-built (deserialized `.jtsi`) indexer under its pattern's structural key. */
    internal fun registerPrebuiltIndexer(indexer: IndexerImpl) {
        indexers[PatternKey(indexer.pattern)] = indexer
    }

    override fun contains(id: Int): Boolean =
        store.any { it.id == id } || delegateClosure().any { d -> d.store.any { it.id == id } }

    override fun match(
        src: Expression,
        dst: Atom
    ): List<Atom> {
        // No save/restore here — bindings must be visible to the caller after match returns

        // Conjunction pattern `(, p1 p2 ... pn)`: `,` is a plain Symbol; its semantics live here.
        if (isConjunction(src)) {
            return matchConjunction(src, dst)
        }

        val indexer = indexerFor(src)
        val own = matchWith(indexer, src, dst, JettaProgram.currentWatermark())
        if (delegates.isEmpty()) return own

        // Delegated spaces ignore this program's watermark: a module's facts became visible when
        // its `import!` ran, which already is a point in the run order.
        var out: ArrayList<Atom>? = null
        for (q in delegateQueries(indexer, src)) {
            if (q.indexer.isEmptyIndex()) continue
            val more = q.space.matchWith(q.indexer, src, dst, -1)
            if (more.isEmpty()) continue
            if (out == null) out = ArrayList(own)
            out.addAll(more)
        }
        return out ?: own
    }

    private fun indexerFor(src: Expression): IndexerImpl =
        indexers.getOrPut(PatternKey(src)) { IndexerImpl(src).also { it.index(this, src) } }

    /**
     * The delegated spaces' indexes for this pattern, cached on the pattern's own index
     * ([IndexerImpl.delegateQueries]) and rebuilt when [delegationEpoch] moves.
     */
    private fun delegateQueries(indexer: IndexerImpl, src: Expression): List<DelegateQuery> {
        if (indexer.delegateEpoch != delegationEpoch) {
            // A delegate with no trie candidate is dropped rather than given an (empty) index, so
            // a search over ever-new patterns leaves no garbage indexes in the library. Safe: an
            // index is built from exactly these candidates.
            indexer.delegateQueries = delegateClosure().mapNotNull { d ->
                if (d.candidateIndices(src).isEmpty()) null else DelegateQuery(d, d.indexerFor(src))
            }
            indexer.delegateEpoch = delegationEpoch
        }
        return indexer.delegateQueries
    }

    /** [match] against one space's own index, at the given watermark (-1 = see everything). */
    private fun matchWith(indexer: IndexerImpl, src: Expression, dst: Atom, wm: Int): List<Atom> {
        val packedIndex = indexer.getPackedIndex()

        logger.trace { "|match| pattern=$src template=$dst matches=${packedIndex.size()}" }

        val size = packedIndex.size()

        // Ordered top-level visibility: with a watermark active (wm >= 0), a match sourced from a
        // fact declared at/after the running `!`-form is invisible, both to `match &self …` and to
        // the reduction fallback's `(= (f args) $r)` lookup. wm < 0 takes the fast paths below.
        if (wm >= 0) {
            val out = ArrayList<Atom>(size)
            for (matchIndex in 0 until size) {
                val m = packedIndex.getMatch(matchIndex)
                // A match comes from one stored fact, so all its bindings share a storeIndex. A
                // match that binds nothing carries none and is not filtered (a known gap; a `(= …)`
                // lookup always binds its result variable).
                val storeIndex = m.storeIndexOrNull()
                if (storeIndex >= 0 && !isVisible(storeIndex, wm)) continue
                val bindings = packedIndex.resolveToAtoms(matchIndex, this)
                val result = substituteVariablesA(dst, bindings)
                val spaceVarSubs = packedIndex.getSpaceVarSubstitutions(matchIndex)
                val final = applySpaceVarSubstitutions(result, spaceVarSubs)
                if (enablePerCallBindings) {
                    writeBindingsToVariablesA(src, bindings)
                    out.add(BoundAtom(final, bindings))
                } else {
                    out.add(final)
                }
            }
            return out
        }

        // Single result: no BoundAtom. Foliation only isolates SEVERAL branches from each other;
        // with one, writing its bindings into the caller's frame is enough, since lookups search
        // the whole stack. Most `match &self` calls in backward chaining yield 0 or 1 rows.
        if (enablePerCallBindings && size == 1) {
            // Store atoms are immutable, so bindings share them directly (no SAtom round-trip).
            val bindings = packedIndex.resolveToAtoms(0, this)
            val result = substituteVariablesA(dst, bindings)
            val spaceVarSubs = packedIndex.getSpaceVarSubstitutions(0)
            val final = applySpaceVarSubstitutions(result, spaceVarSubs)
            writeBindingsToVariablesA(src, bindings)
            logger.trace { "|match| result[0] = $final (spaceVarSubs=$spaceVarSubs, elided)" }
            return listOf(final)
        }

        return (0 until size).map { matchIndex ->
            // The map is keyed by exactly this pattern's variables and is fresh per branch, so it
            // doubles as the BoundAtom snapshot (read-only downstream).
            val bindings = packedIndex.resolveToAtoms(matchIndex, this)
            val result = substituteVariablesA(dst, bindings)
            val spaceVarSubs = packedIndex.getSpaceVarSubstitutions(matchIndex)
            val final = applySpaceVarSubstitutions(result, spaceVarSubs)
            if (enablePerCallBindings) {
                writeBindingsToVariablesA(src, bindings)
                logger.trace { "|match| result[$matchIndex] = $final (spaceVarSubs=$spaceVarSubs)" }
                BoundAtom(final, bindings)
            } else {
                final
            }
        }
    }

    /**
     * Write each of the pattern's bound variables up into the current Matcher frame, so the
     * caller observes bindings produced by this match (upward propagation — see Matcher.pop).
     */
    private fun writeBindingsToVariablesA(pattern: Atom, bindings: Map<String, Atom>) {
        when (pattern) {
            is Variable -> bindings[pattern.name]?.let { Matcher.setBinding(pattern.name, it) }
            is Expression -> pattern.atoms.forEach { writeBindingsToVariablesA(it, bindings) }
            else -> {}
        }
    }

    /** Render `dst`, substituting each bound Variable with its Atom value (unbound vars stay). */
    private fun substituteVariablesA(atom: Atom, bindings: Map<String, Atom>): Atom {
        return when (atom) {
            is Variable -> bindings[atom.name] ?: atom
            is Expression -> Expression(
                atoms = atom.atoms.map { substituteVariablesA(it, bindings) },
                type = atom.type,
                resolved = atom.resolved
            )
            else -> atom
        }
    }

    private fun applySpaceVarSubstitutions(atom: Atom, subs: Map<String, SAtom>): Atom {
        if (subs.isEmpty()) return atom
        return when (atom) {
            is Variable -> subs[atom.name]?.toAtom() ?: atom
            is Expression -> Expression(
                atoms = atom.atoms.map { applySpaceVarSubstitutions(it, subs) },
                type = atom.type,
                resolved = atom.resolved
            )

            else -> atom
        }
    }

    /**
     * Extract an atom from a stored expression using a packed binding.
     */
    fun extractAtom(packed: PackedBinding): SAtom {
        var current: Atom = store[packed.storeIndex]

        for (index in packed.atomPath) {
            current = when (current) {
                is Expression -> current.atoms[index]
                else -> throw IllegalStateException("Invalid path in PackedBinding: cannot traverse non-expression")
            }
        }
        return current.toSAtom()
    }

    /**
     * Like [extractAtom] but returns the raw store [Atom], no SAtom conversion. The reference
     * points into the store; callers must treat it as read-only.
     */
    internal fun extractAtomRaw(packed: PackedBinding): Atom {
        var current: Atom = store[packed.storeIndex]
        for (index in packed.atomPath) {
            current = when (current) {
                is Expression -> current.atoms[index]
                else -> throw IllegalStateException("Invalid path in PackedBinding: cannot traverse non-expression")
            }
        }
        return current
    }

    override fun chunks(numberOfChunks: Int): List<Iterator<Expression>> {
        require(numberOfChunks > 0) { "Number of chunks must be positive" }

        if (store.isEmpty()) {
            return List(numberOfChunks) { emptyList<Expression>().iterator() }
        }

        val chunkSize = (store.size + numberOfChunks - 1) / numberOfChunks // Ceiling division

        return (0 until numberOfChunks).map { chunkIndex ->
            val startIndex = chunkIndex * chunkSize
            val endIndex = minOf(startIndex + chunkSize, store.size)

            if (startIndex < store.size) {
                store.subList(startIndex, endIndex).iterator()
            } else {
                emptyList<Expression>().iterator()
            }
        }
    }

    /**
     * Get store size for indexing purposes.
     */
    internal fun getStoreSize(): Int = store.size

    /** Store atom at [index] — for the indexer to re-check trie candidates. */
    internal fun storeAt(index: Int): Expression = store[index]

    /**
     * Store indices whose atom could match [pattern], via the structural trie — a superset
     * (structural compatibility only; exact variable-consistency check stays in the indexer).
     * Ascending, so the indexer's results keep store order. O(pattern), not O(store).
     */
    internal fun candidateIndices(pattern: Expression): List<Int> = disc.lookup(pattern)

    // ---------------------------------------------------------------------
    // Conjunction matching: `(, p1 p2 ... pn)` patterns
    // ---------------------------------------------------------------------
    //
    // Find assignments satisfying every sub-pattern, with shared variables agreeing.
    // Join by substitution: bindings accumulated from p1..p(i-1) are substituted into pi
    // before its indexer runs (if p1 binds $x=Sam, p2 is matched with `Sam` in place of $x),
    // so agreement is enforced by specializing the pattern rather than by post-filtering
    // a cartesian product. `partial` holds one binding map per surviving branch.
    //
    // Only CONCRETE (non-Variable) bindings are substituted: a binding to a stored variable
    // would inject a name the next indexer treats as a query variable. Hence a
    // concrete-vs-concrete conflict in mergeBindings cannot arise; that check is defensive.
    // Nested conjunctions recurse through matchOneAsBindings.

    private fun isConjunction(src: Expression): Boolean {
        val head = src.atoms.firstOrNull() ?: return false
        return head is Symbol && head.name == ","
    }

    private fun matchConjunction(src: Expression, dst: Atom): List<Atom> {
        val branches = joinConjunctionBranches(src.atoms.drop(1))

        return branches.map { b ->
            // As in the single-pattern path: render dst, foliate, and propagate bindings upward.
            val rendered = applyBindingMap(dst, b)
            if (enablePerCallBindings) {
                b.forEach { (name, atom) -> Matcher.setBinding(name, atom) }
                logger.trace { "|matchConjunction| branch bindings=$b result=$rendered" }
                BoundAtom(rendered, b.toMutableMap())
            } else {
                rendered
            }
        }
    }

    /**
     * Join loop shared by [matchConjunction] and nested conjunctions in [matchOneAsBindings]:
     * the binding-map branches that survive constraining on each sub-pattern in turn.
     */
    private fun joinConjunctionBranches(subPatterns: List<Atom>): List<Map<String, Atom>> {
        // Seed: one empty branch.
        var partial: List<Map<String, Atom>> = listOf(emptyMap())

        for (sub in subPatterns) {
            if (sub !is Expression) {
                // Ill-formed conjunct (e.g. a bare Variable under `,`): skip it.
                logger.warn { "|matchConjunction| skipping non-Expression sub-pattern: $sub" }
                continue
            }

            val next = mutableListOf<Map<String, Atom>>()

            for (b in partial) {
                // Shared-variable agreement: substitute b's concrete values into the sub-pattern.
                val specialized = substituteConcreteBindings(sub, b) as? Expression
                    ?: continue  // defensive: substituteConcreteBindings on Expression always yields Expression

                for (m in matchOneAsBindings(specialized)) {
                    val merged = mergeBindings(b, m) ?: continue
                    next.add(merged)
                }
            }

            partial = next
            if (partial.isEmpty()) break
        }

        return partial
    }

    /**
     * Match a single pattern and return each match's query-variable bindings instead of a
     * rendered dst. A nested `(, ...)` recurses through the join loop.
     */
    private fun matchOneAsBindings(pattern: Expression): List<Map<String, Atom>> {
        if (isConjunction(pattern)) {
            return joinConjunctionBranches(pattern.atoms.drop(1))
        }
        val indexer = indexerFor(pattern)
        val own = matchOneWith(indexer, pattern)
        if (delegates.isEmpty()) return own
        // Fan out per sub-pattern, not per conjunction, so one conjunct can match the program
        // and the next its library.
        var out: ArrayList<Map<String, Atom>>? = null
        for (q in delegateQueries(indexer, pattern)) {
            if (q.indexer.isEmptyIndex()) continue
            val more = q.space.matchOneWith(q.indexer, pattern)
            if (more.isEmpty()) continue
            if (out == null) out = ArrayList(own)
            out.addAll(more)
        }
        return out ?: own
    }

    /** [matchOneAsBindings] against one space's own index. */
    private fun matchOneWith(indexer: IndexerImpl, pattern: Expression): List<Map<String, Atom>> {
        val packedIndex = indexer.getPackedIndex()
        val varNames = VariableSchema.fromPattern(pattern).variableNames

        return (0 until packedIndex.size()).map { mi ->
            // resolve() already applies space-var substitutions to leaf atoms.
            val bindings = packedIndex.resolve(mi, this)
            val out = mutableMapOf<String, Atom>()
            varNames.forEach { name ->
                bindings[name]?.let { sa -> out[name] = sa.toAtom() }
            }
            out
        }
    }

    /**
     * Replace each Variable with its value from `map`, but only when that value is not itself
     * a Variable — the join's load-bearing invariant (see the conjunction section header).
     */
    private fun substituteConcreteBindings(atom: Atom, map: Map<String, Atom>): Atom {
        return when (atom) {
            is Variable -> {
                val bound = map[atom.name]
                if (bound != null && bound !is Variable) bound else atom
            }
            is Expression -> Expression(
                atoms = atom.atoms.map { substituteConcreteBindings(it, map) },
                type = atom.type,
                resolved = atom.resolved
            )
            else -> atom
        }
    }

    /**
     * Combine two branches' bindings. The result covers every variable in
     * either map. On overlap:
     *   - concrete vs Variable → concrete wins;
     *   - two Variables → keep `a`'s (both are symbolically free; choice is arbitrary);
     *   - two equal concretes → no-op;
     *   - two unequal concretes → return null (conflict; unreachable under concrete-only
     *     substitution, kept defensively).
     */
    private fun mergeBindings(a: Map<String, Atom>, b: Map<String, Atom>): Map<String, Atom>? {
        val result = a.toMutableMap()
        for ((name, valueB) in b) {
            val valueA = result[name]
            when {
                valueA == null -> result[name] = valueB
                valueA is Variable -> result[name] = valueB  // prefer non-Variable (or other Variable — same effect)
                valueB is Variable -> { /* keep a — already non-Variable wins */ }
                valueA == valueB -> { /* equal concretes, no-op */ }
                else -> return null  // concrete-vs-concrete mismatch — unreachable under current substitution rule
            }
        }
        return result
    }

    /**
     * Render the `dst` template with a branch's bindings. Unlike substituteConcreteBindings,
     * substitutes every bound variable; unbound ones stay.
     */
    private fun applyBindingMap(atom: Atom, map: Map<String, Atom>): Atom {
        return when (atom) {
            is Variable -> map[atom.name] ?: atom
            is Expression -> Expression(
                atoms = atom.atoms.map { applyBindingMap(it, map) },
                type = atom.type,
                resolved = atom.resolved
            )
            else -> atom
        }
    }

    companion object {
        /**
         * Bumped by every [addDelegate] and by any change to a delegated space; closure and
         * query-plan caches are keyed on it. Global because a delegate gained deep in the graph
         * widens what all its ancestors read.
         */
        @Volatile
        private var delegationEpoch: Long = 0

        private val instance = SpaceImpl()

        @JvmStatic
        fun getInstance(): Space {
            return instance
        }
    }
}