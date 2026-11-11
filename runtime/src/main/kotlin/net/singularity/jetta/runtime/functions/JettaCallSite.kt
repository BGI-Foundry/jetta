package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.Matcher
import java.lang.invoke.CallSite
import java.lang.invoke.ConstantCallSite
import java.lang.invoke.MethodHandles
import java.lang.invoke.MethodType

/**
 * The call sites compiled code reaches the [Evaluator] through.
 *
 * [dispatch] serves every `(head args...)` application that static codegen cannot lower to
 * `INVOKESTATIC`: variable heads (`($f x y)`), expression heads (`((curry +) 2)`), and any other
 * call shape that escapes static dispatch. Resolution order:
 *  1. a [JettaFunction] head (a compiled lambda) is invoked directly;
 *  2. a head naming a compiled function or grounded op of matching arity is linked
 *     ([Evaluator.linkedEntry]);
 *  3. with a JIT env installed, the application is compiled and run ([JettaJit.eval]);
 *  4. otherwise it is evaluated by the space's `(= e $r)` rules ([Evaluator.evaluate]) — by
 *     unification, so free-variable arguments reduce too. No applicable rule: the inert
 *     `(head args...)` is its own normal form, as in the reference.
 *
 * The space name is a static bootstrap argument bound into the dispatch handle by [bootstrap],
 * which returns a [ConstantCallSite]: one dispatcher serves every site, with no per-site caching.
 *
 * The other entry points serve the clause cascade of a compiled function: [reduceRelationalIfFree]
 * and [reduceOrInert] ask the space by unification, [nonReduced] builds the inert call.
 */
object JettaCallSite {

    @JvmStatic
    fun dispatch(spaceName: String, head: Any?, args: Array<Any?>): Any? {
        if (head is JettaFunction) {
            if (ResidualStats.enabled) ResidualStats.hit("dispatch", head, args.size)
            return head.apply(args)
        }
        // A variable head arrives unresolved (`($x arg…)` with `$x` bound by an enclosing branch).
        // Resolve it first: left free, `($x arg…)` would unify as a pattern against every `=` rule.
        val resolvedHead = if (head is Atom) Matcher.resolveBinding(head) else head
        if (ResidualStats.enabled) ResidualStats.hit("dispatch", resolvedHead, args.size)
        // A head naming a compiled function or a grounded operator (`+`, possibly carried as data
        // and applied through a variable) of matching arity is linked through the registry loaded
        // from `.jctx`. Arity mismatch (currying) falls through, and so does a grounded op that
        // answers null (not computable over these operands).
        Evaluator.opHeadName(resolvedHead)?.let { name ->
            Evaluator.linkedEntry(name, args.size, builtins = false)?.let { entry ->
                val result = JettaLinkRegistry.invoke(entry, args)
                if (result != null || !entry.groundedOp) return result
            }
        }
        val callExpr = inertCall(Evaluator.toAtom(resolvedHead), args)
        // With a JIT env installed (REPL / in-process run), compile and run the application, so
        // grounded ops evaluate and user functions link against their compiled classes. Without
        // one (an AOT binary), fall back to rule reduction.
        if (JitEnvRegistry.current() != null) {
            val results = JettaJit.eval(callExpr)
            return when (results.size) {
                0 -> callExpr          // produced nothing — leave the application inert
                1 -> results[0]        // the usual single-valued application
                else -> results        // non-deterministic application — return the bag
            }
        }
        // Evaluated as the reference evaluates the application: an argument the caller passed as
        // data (a `=` form, `(= (= $x $x) T)`) is evaluated, then one step on the head, so a special
        // form constructed mid-reduction is executed and several matching rules union. A single
        // result is returned unwrapped; an empty or multi-element bag is non-determinism.
        val bag = Evaluator.evaluate(spaceName, callExpr)
        return if (bag.size == 1) bag[0] else bag
    }

    /**
     * Relational reduction of compiled function [name] called with a free-variable argument.
     * Returns the result bag, or null (use the ordinary compiled dispatch) when no argument is a
     * bare unbound [Variable].
     *
     * A compiled function is a first-match cascade: a free `$x` fails the guard `(== $x Socrates)`
     * and falls into the wildcard clause, losing the clause that would unify `$x = Socrates`.
     * This path unions over every clause by unification and foliates per-branch bindings, so `$x`
     * reaches the caller (`(ift (Mortal $x) $x)`). Codegen emits the call only for functions that
     * mix a guarded clause with a wildcard clause; it does not reduce arguments applicatively.
     */
    @JvmStatic
    fun reduceRelationalIfFree(spaceName: String, name: String, args: Array<Any?>): List<Atom>? {
        val hasFreeVar = args.any { it is Atom && Matcher.resolveBinding(it) is Variable }
        if (!hasFreeVar) return null
        if (ResidualStats.enabled) ResidualStats.hit("reduceRelationalIfFree", Symbol(name), args.size)
        return Evaluator.reduceRelational(spaceName, resolvedCall(name, args))
    }

    /**
     * Dynamic fallback for compiled equality dispatch, used by `FunctionEmitter.emitMatch` when
     * every clause guard fails: look up `(= (name args…) $r)` by unification against the space.
     * This binds free-variable arguments the `==` guards cannot (`(prevents (making $y) …)` binds
     * `$y`) and returns the full bag of `BoundAtom`s, which the surrounding `flat-map?`/`map?`
     * foliate per branch. No rule unifies: the inert `(name args…)`.
     */
    @JvmStatic
    fun reduceOrInert(spaceName: String, name: String, args: Array<Any?>): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("reduceOrInert", Symbol(name), args.size)
        val callExpr = resolvedCall(name, args)
        return Evaluator.ruleBodies(spaceName, callExpr).ifEmpty { listOf(callExpr) }
    }

    /**
     * Build the inert form `(name args…)` for the non-reduction fallback emitted by
     * `FunctionEmitter.emitMatch`: when no clause of a compiled function matches, MeTTa leaves the
     * call as its own normal form. Values are wrapped as [dispatch] wraps them, so both inert forms
     * are structurally identical.
     */
    @JvmStatic
    fun nonReduced(name: String, args: Array<Any?>): Expression = inertCall(Symbol(name), args)

    /**
     * Bootstrap method for `invokedynamic` JIT-eval sites. `invokedType` is
     * `(Object, Object[]) -> Object` — head plus arg array, result boxed.
     * [spaceName] is a static bootstrap argument baked at the call site (the
     * owning module's space name); it is bound as `dispatch`'s leading argument.
     */
    @JvmStatic
    fun bootstrap(
        @Suppress("UNUSED_PARAMETER") caller: MethodHandles.Lookup,
        @Suppress("UNUSED_PARAMETER") name: String,
        invokedType: MethodType,
        spaceName: String,
    ): CallSite {
        val target = INTERNAL_LOOKUP.findStatic(
            JettaCallSite::class.java,
            "dispatch",
            MethodType.methodType(
                Any::class.java,
                String::class.java,
                Any::class.java,
                Array<Any?>::class.java,
            ),
        )
        val bound = MethodHandles.insertArguments(target, 0, spaceName)
        return ConstantCallSite(bound.asType(invokedType))
    }

    /** `(head args…)` with each argument as an atom. */
    private fun inertCall(head: Atom, args: Array<Any?>): Expression {
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(head)
        args.forEach { atoms.add(Evaluator.toAtom(it)) }
        return Expression(atoms)
    }

    /** `(name args…)` with the bindings of the arguments' variables substituted. */
    private fun resolvedCall(name: String, args: Array<Any?>): Expression {
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(Symbol(name))
        args.forEach { atoms.add(Matcher.resolveDeep(Evaluator.toAtom(it))) }
        return Expression(atoms)
    }

    private val INTERNAL_LOOKUP: MethodHandles.Lookup = MethodHandles.lookup()
}
