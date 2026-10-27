package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.logger.Logger
import net.singularity.jetta.runtime.space.Space

object Matcher {
    /**
     * Per-thread binding state, bundled in one holder so the hot path pays a single
     * `ThreadLocal.get()`. [bound] is the running total of entries across all frames,
     * maintained at every mutation site, so `bound == 0` is an O(1) "nothing is bound
     * anywhere" test ([allFramesEmpty]); deep stacks are usually entirely empty.
     * No code depends on frame iteration order.
     */
    private class Frames {
        @JvmField val stack = ArrayDeque<MutableMap<String, Atom>>().also { it.addLast(HashMap()) }
        @JvmField var bound = 0
    }
    private val frames = ThreadLocal.withInitial { Frames() }
    private val log = Logger.getLogger(Matcher::class.java)

    @JvmStatic
    fun push() {
        val f = frames.get()
        val d = f.stack.size - 1
        f.stack.addLast(HashMap())
        if (log.isTraceEnabled) log.trace {
            val caller = try {
                throw Exception()
            } catch (e: Exception) {
                e.stackTrace.getOrNull(3)
            }
            val indent = "  ".repeat(d)
            "|call| ${indent}push #$d -> ${caller ?: "unknown"}"
        }
    }

    @JvmStatic
    fun pop() {
        val f = frames.get()
        val stack = f.stack
        val childFrame = stack.removeLast()
        // Propagate bindings from child to parent so callers see bindings produced by callees
        // (e.g. match results): a captured Variable must resolve to a value bound deep in a
        // callee chain. Keep [bound] in sync: keys colliding with the parent's shrink the total.
        val childSize = childFrame.size
        if (childSize != 0 && stack.isNotEmpty()) {
            val parent = stack.last()
            val before = parent.size
            parent.putAll(childFrame)
            f.bound += parent.size - before
        }
        f.bound -= childSize
        if (log.isTraceEnabled) log.trace {
            val caller = try {
                throw Exception()
            } catch (e: Exception) {
                e.stackTrace.getOrNull(3)
            }
            val indent = "  ".repeat(stack.size - 1)
            "|call| ${indent}pop  #${stack.size - 1} <- ${caller ?: "unknown"} (propagated: ${childFrame.keys})"
        }
    }

    /**
     * Clear the contents of every binding frame, keeping the stack depth (push/pop balance)
     * intact. Emitted between top-level `!` runs in `__main`: each run is an independent query,
     * so a variable bound in one must not leak into the next.
     */
    @JvmStatic
    fun clearAll() {
        val f = frames.get()
        f.stack.forEach { it.clear() }
        f.bound = 0
    }

    /**
     * The current (top) frame. Read-only for callers: writes must go through [setBinding] /
     * [installBindings] / [clearTop] / [pop] so the [Frames.bound] counter stays exact.
     */
    @JvmStatic
    fun getBindings(): MutableMap<String, Atom> = frames.get().stack.last()

    @JvmStatic
    fun setBinding(name: String, value: Atom) {
        if (log.isTraceEnabled) log.trace { "|bind| $name = $value" }
        val f = frames.get()
        if (f.stack.last().put(name, value) == null) f.bound++
    }

    /** Bulk-install [bindings] into the current (top) frame, keeping [Frames.bound] in sync. */
    @JvmStatic
    fun installBindings(bindings: Map<String, Atom>) {
        if (bindings.isEmpty()) return
        val f = frames.get()
        val top = f.stack.last()
        val before = top.size
        top.putAll(bindings)
        f.bound += top.size - before
    }

    /**
     * Materialise and foliate a non-deterministic branch result (once per branch result):
     *  1. Substitute the branch's bound variables into it, as [resolveDeep] does.
     *  2. Wrap it in a [BoundAtom] carrying the top frame, which holds exactly what this branch
     *     bound. This keeps sibling branches isolated: [pop]'s upward merge is last-wins, so a
     *     free var shared across a conjunction like `(And (croaks $x) (eat_flies $x))` would
     *     otherwise collapse to the last branch's binding.
     *
     * When nothing is bound anywhere the value is returned untouched. A result that already is
     * a [BoundAtom] keeps its own bindings, merged over the frame's so they win.
     */
    @JvmStatic
    fun foliate(value: Any?): Any? {
        val f = frames.get()
        if (value is BoundAtom) {
            val top = f.stack.last()
            if (top.isEmpty()) return value
            val merged = HashMap<String, Atom>(top)
            merged.putAll(value.bindings)
            return BoundAtom(value.atom, merged)
        }
        if (f.bound == 0) return value // nothing to resolve or foliate (hot path)
        val top = f.stack.last()
        if (top.isEmpty()) return if (value is Atom) resolveDeepRec(value) else value
        // A raw boxed primitive from a value-typed branch is wrapped in a Grounded so its
        // bindings can still be foliated.
        val resolved: Atom = if (value is Atom) resolveDeepRec(value) else Grounded(value)
        return BoundAtom(resolved, HashMap(top))
    }

    /** Clear only the current (top) frame, keeping [Frames.bound] in sync. */
    @JvmStatic
    fun clearTop() {
        val f = frames.get()
        val top = f.stack.last()
        f.bound -= top.size
        top.clear()
    }

    // called only from JeTTa programs
    @Suppress("unused")
    @JvmStatic
    fun resolveBinding(atom: Atom): Atom {
        val target = if (atom is BoundAtom) {
            installBindings(atom.bindings)
            atom.atom
        } else atom

        if (target is Variable) {
            // Search from top of stack downward
            val stack = frames.get().stack
            for (i in stack.indices.reversed()) {
                val bound = stack.elementAt(i)[target.name]
                if (bound != null) return bound
            }
        }
        return target
    }

    /**
     * Like [resolveBinding] but recurses into sub-expressions, so `$z` in `(stop $z)` is
     * substituted too. Free variables are left intact.
     */
    fun resolveDeep(atom: Atom): Atom {
        // Nothing bound anywhere: skip the tree rebuild. A top-level BoundAtom still installs its
        // own bindings, so it is excluded; BoundAtoms only ever wrap a top-level match result.
        if (atom !is BoundAtom && allFramesEmpty()) return atom
        return resolveDeepRec(atom)
    }

    private fun resolveDeepRec(atom: Atom): Atom = when (val resolved = resolveBinding(atom)) {
        is Expression -> Expression(resolved.atoms.map { resolveDeepRec(it) }, position = resolved.position)
        else -> resolved
    }

    // O(1): the invariant `bound == 0` means every frame on the stack is empty. See [Frames].
    private fun allFramesEmpty(): Boolean = frames.get().bound == 0

    fun match(space: Space, src: Expression, dst: Atom): List<Atom> =
        space.match(src, dst)


    /**
     * Structural pattern match: checks if [candidate] matches [pattern].
     *
     * - [Variable] in the pattern matches any atom (wildcard).
     * - [Symbol] must match by name.
     * - [Grounded] must match by value.
     * - [Expression] must have the same arity and each atom must match recursively.
     *
     * This is used by the code generator to evaluate conditions on
     * destructured match branches, e.g. `$var0 == (Pair $a $b)`.
     */
    @JvmStatic
    fun structuralMatch(candidate: Atom, pattern: Atom): Boolean {
        return when (pattern) {
            is Variable -> true
            is Symbol -> candidate is Symbol && candidate.name == pattern.name
            is Grounded<*> -> candidate is Grounded<*> && candidate.value == pattern.value
            is Expression -> {
                if (candidate !is Expression) return false
                if (candidate.atoms.size != pattern.atoms.size) return false
                // Indexed loop, not `zip().all{}`: hot path, and zip allocates at every level.
                for (i in pattern.atoms.indices) {
                    if (!structuralMatch(candidate.atoms[i], pattern.atoms[i])) return false
                }
                true
            }
            else -> candidate == pattern
        }
    }
}