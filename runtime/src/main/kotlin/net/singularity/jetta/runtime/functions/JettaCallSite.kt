package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.Matcher
import java.lang.invoke.CallSite
import java.lang.invoke.ConstantCallSite
import java.lang.invoke.MethodHandles
import java.lang.invoke.MethodType

/**
 * Runtime dispatcher for `(head args...)` applications that static codegen cannot lower to
 * `INVOKESTATIC`: variable heads (`($f x y)`), expression heads (`((curry +) 2)`), and any other
 * call shape that escapes static dispatch.
 *
 * Resolution order at [dispatch]:
 *  1. a [JettaFunction] head (a compiled lambda) is invoked directly;
 *  2. a head naming a registered compiled function or grounded op is linked through
 *     [JettaLinkRegistry];
 *  3. with a JIT env installed, the application is compiled and run ([JettaJit.eval]);
 *  4. otherwise it is reduced by the space's `(= e $r)` rules ([reduceToBag]) — by unification,
 *     so free-variable arguments reduce too. No applicable rule: the inert `(head args...)` is
 *     its own normal form, as in the reference.
 *
 * The space name is a static bootstrap argument bound into the dispatch handle by [bootstrap],
 * which returns a [ConstantCallSite]: one dispatcher serves every site, with no per-site caching.
 */
object JettaCallSite {

    /** Reduction budget — guards against non-terminating rule cycles like `(= (foo) (foo))`. */
    private const val MAX_REDUCTION_STEPS = 1024

    /** Nesting budget for [reduceTemplateBag]'s applicative walk, and a cap on how far one
     *  template may fork. A template is a written term, so both are far above anything real. */
    private const val MAX_TEMPLATE_DEPTH = 64
    private const val MAX_TEMPLATE_BRANCHES = 1024

    /** `quote` — a data boundary the template walk does not enter. */
    private const val QUOTE_HEAD = "quote"

    @JvmStatic
    fun dispatch(spaceName: String, head: Any?, args: Array<Any?>): Any? {
        if (head is JettaFunction) return head.apply(args)
        // A variable head arrives unresolved (`($x arg…)` with `$x` bound by an enclosing branch).
        // Resolve it first: left free, `($x arg…)` would unify as a pattern against every `=` rule.
        val resolvedHead = if (head is Atom) Matcher.resolveBinding(head) else head
        // A head naming a compiled function or a grounded operator (`+`, possibly carried as data
        // and applied through a variable) of matching arity is linked through the registry loaded
        // from `.jctx`. Arity mismatch (currying) falls through, and so does a grounded op that
        // answers null (not computable over these operands).
        opHeadName(resolvedHead)?.let { name ->
            JettaLinkRegistry.lookup(name)?.let { entry ->
                if (entry.paramTypes.size == args.size) {
                    val result = JettaLinkRegistry.invoke(entry, args)
                    if (result != null || !entry.groundedOp) return result
                }
            }
        }
        val callExpr = buildInertExpression(resolvedHead, args)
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
        // Reduce to a bag, so a special form constructed mid-reduction is executed and several
        // matching rules union. A single result is returned unwrapped; an empty or multi-element
        // bag is non-determinism for the caller.
        val bag = reduceToBag(spaceName, callExpr, 0)
        return if (bag.size == 1) bag[0] else bag
    }

    /**
     * Rewrite [atom] by the `(= atom $r)` rules of [spaceName] to its normal form. Used by grounded
     * ops whose argument arrived inert because its head became a rule head only at run time
     * (a rule installed by `add-atom`). A term with no applicable rule is returned unchanged.
     */
    @JvmStatic
    fun reduce(spaceName: String, atom: Atom): Atom = reduceToFixedPoint(spaceName, atom)

    /**
     * Evaluate [atom] with the full reducer [dispatch] uses (rules, special forms, multi-rule
     * union) and answer the whole bag. Used where a term arrives as data and must be evaluated,
     * e.g. a `match` whose template is a bare variable bound to a rule body, which hyperon
     * evaluates before returning.
     */
    @JvmStatic
    fun reduceBag(spaceName: String, atom: Atom): List<Atom> = reduceToBag(spaceName, atom, 0)

    /**
     * Canonical MeTTa evaluation: repeatedly rewrite `current` via a space rule
     * `(= current $r)` until it no longer changes (its normal form) or the
     * reduction budget / a cycle is hit. Non-Expression atoms and empty
     * expressions are already normal forms.
     */
    private fun reduceToFixedPoint(spaceName: String, atom: Atom): Atom {
        var current = atom
        val seen = HashSet<Atom>()
        var steps = 0
        while (current is Expression && current.atoms.isNotEmpty()) {
            if (steps++ >= MAX_REDUCTION_STEPS) break
            if (!seen.add(current)) break // cycle — bail at this symbolic fixed point
            val reduced = reduceOnce(spaceName, current) ?: break
            if (reduced == current) break // rule matched but produced the same term
            current = reduced
        }
        return current
    }

    /**
     * Reduce [atom] to its normal-form bag. A term matching more than one `(= term $r)` rule
     * reduces via each and the results union, as in hyperon. Otherwise [reduceToFixedPoint] drives
     * rewriting, and a normal form that is a runtime-constructed special form
     * (`match`/`if`/`==`/`empty`/`let`) is executed by [executeSpecialForm], each produced element
     * reduced again. Any other normal form is its own singleton. [depth] bounds the recursion.
     */
    private fun reduceToBag(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        if (depth >= MAX_REDUCTION_STEPS) return listOf(atom)
        // Multi-rule union. Only genuine multiplicity branches here; the 0/1-rule case takes the
        // cycle-safe single-valued spine below. The rule query honours the ordered-semantics
        // watermark, so a rule declared below the running `!`-form does not widen the branch.
        if (atom is Expression && atom.atoms.isNotEmpty()) {
            val bodies = allRuleBodies(spaceName, atom)
            if (bodies.size > 1) return bodies.flatMap { reduceToBag(spaceName, unwrapBound(it), depth + 1) }
        }
        val nf = reduceToFixedPoint(spaceName, atom)
        // `Empty` is the reference interpreter's marker for "no result", not a symbol that can be
        // a value: its own stdlib defines `(= (empty) Empty)`, and reducing to it yields the empty
        // bag.
        if (nf is Symbol && nf.name == EMPTY_RESULT) return emptyList()
        val bag = executeSpecialForm(spaceName, nf, depth) ?: return listOf(nf)
        return bag.flatMap { reduceToBag(spaceName, unwrapBound(it), depth + 1) }
    }

    /**
     * Every `(= expr $r)` rule body in the space, honouring the ordered-semantics watermark. Each
     * result is a [BoundAtom] carrying its rule's bindings (already substituted into the body).
     */
    private fun allRuleBodies(spaceName: String, expr: Expression): List<Atom> {
        if (isRuntimeOwnedHead(expr)) return emptyList()
        val r = Variable(REDUCE_VAR)
        val pattern = Expression(listOf(Special(PATTERN_EQ), expr, r))
        return JettaProgram.match(spaceName, pattern, r)
    }

    /**
     * Is [expr] headed by a form the runtime implements ([executeSpecialForm])? Then a space `=`
     * rule for it is ignored and the runtime's implementation answers — the run-time half of
     * `Context.markDefinitionsShadowedByRuntime`. E.g. the stdlib's
     * `(= (let $pattern $atom $template) (unify …))` would rewrite `let` onto a minimal-MeTTa
     * `unify` this reducer does not execute.
     */
    private fun isRuntimeOwnedHead(expr: Expression): Boolean =
        opHeadName(expr.atoms.firstOrNull()) in RUNTIME_OWNED_HEADS ||
            // An unbound variable head is not an operator: queried as `(= ($a b) $r)` it unifies
            // with every rule of that arity, each reduced in turn — exponential, and not what the
            // reference does.
            Matcher.resolveBinding(expr.atoms.firstOrNull() ?: return false) is Variable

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
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(Symbol(name))
        args.forEach { atoms.add(resolveDeep(toAtom(it))) }
        return reduceRelationalBag(spaceName, Expression(atoms), 0)
    }

    /**
     * Reduce [atom] relationally to a bag of [BoundAtom]s, each carrying its branch's bindings:
     * union over all `(= atom $r)` rule bodies by unification, each reduced under its own
     * [Matcher] frame ([foliateBranches]). A constructed special form is executed; a grounded op
     * or compiled function is finished via the registry; anything else is its own normal form.
     * Arguments are not reduced applicatively.
     */
    private fun reduceRelationalBag(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        if (depth >= MAX_REDUCTION_STEPS) return listOf(atom)
        if (atom is Expression && atom.atoms.isNotEmpty()) {
            allRuleBodies(spaceName, atom).takeIf { it.isNotEmpty() }?.let { bodies ->
                return foliateBranches(spaceName, bodies, depth)
            }
            executeSpecialForm(spaceName, atom, depth)?.let { produced ->
                return foliateBranches(spaceName, produced, depth)
            }
            reduceViaRegistry(atom)?.let { return reduceRelationalBag(spaceName, it, depth + 1) }
        }
        return listOf(atom)
    }

    /**
     * For each branch [source] (a match/rule result, possibly a [BoundAtom]): push a frame, install
     * its bindings, reduce it relationally one level deeper, and foliate the frame's bindings onto
     * each result — then pop. Mirrors `simpleFlatMap`'s push/installBindings/foliate/pop so the
     * per-branch bindings survive to the caller and sibling branches stay isolated.
     */
    private fun foliateBranches(spaceName: String, sources: List<Atom>, depth: Int): List<Atom> {
        val out = ArrayList<Atom>()
        for (source in sources) {
            Matcher.push()
            try {
                val body = if (source is BoundAtom) {
                    Matcher.installBindings(source.bindings)
                    source.atom
                } else source
                for (res in reduceRelationalBag(spaceName, body, depth + 1)) {
                    (Matcher.foliate(res) as? Atom)?.let { out.add(it) }
                }
            } finally {
                Matcher.pop()
            }
        }
        return out
    }

    /**
     * Execute a special form produced mid-reduction and return its result bag, or null when [atom]
     * is not one (the caller keeps it as its own singleton). A `match`/`if`/`==`/`empty`/`let`
     * built by a rule body at run time has no compiled node, so it is interpreted here against the
     * live space. Fires only for these heads at their exact arity.
     */
    private fun executeSpecialForm(spaceName: String, atom: Atom, depth: Int): List<Atom>? {
        val atoms = (atom as? Expression)?.atoms ?: return null
        if (atoms.isEmpty()) return null
        return when (opHeadName(atoms[0])) {
            // (match <space> <pattern> <template>) — run against the live space. Each result may
            // be a BoundAtom carrying its bindings.
            SPECIAL_MATCH -> if (atoms.size == 4) JettaProgram.match(atoms[1], atoms[2], atoms[3]) else null
            // (empty) — the empty result bag (hyperon's `empty` grounded function).
            SPECIAL_EMPTY -> if (atoms.size == 1) emptyList() else null
            // (if <cond> <then> <else>) — reduce the condition (executing any nested special
            // form, e.g. the `==` guard), pick ONE branch lazily; the caller reduces it.
            SPECIAL_IF -> if (atoms.size == 4) {
                val cond = reduceToBag(spaceName, atoms[1], depth + 1).firstOrNull()
                listOf(if (cond != null && JettaProgram.isTruthy(cond)) atoms[2] else atoms[3])
            } else null
            // (== a b) — structural equality of the reduced operands; yields True/False.
            SPECIAL_EQ -> if (atoms.size == 3) {
                val a = reduceToBag(spaceName, atoms[1], depth + 1).firstOrNull() ?: atoms[1]
                val b = reduceToBag(spaceName, atoms[2], depth + 1).firstOrNull() ?: atoms[2]
                listOf(if (a == b) TRUE_SYMBOL else FALSE_SYMBOL)
            } else null
            // (let <pattern> <value> <body>) — a `let` built by a rule body at run time (a source
            // `let` is lowered by `LetRewriter`), e.g. the reference's
            // `(= ((lambda $var $body) $arg) (let $var $arg $body))`. Evaluate the value, unify the
            // pattern against each result, and answer the substituted body for the caller to
            // reduce. A value that does not unify contributes nothing, as in `letMatch`.
            SPECIAL_LET -> if (atoms.size == 4) {
                reduceToBag(spaceName, atoms[2], depth + 1).mapNotNull { value ->
                    val s = HashMap<String, Atom>()
                    if (TypeEngine.unify(atoms[1], unwrapBound(value), s)) {
                        TypeEngine.resolve(atoms[3], s)
                    } else null
                }
            } else null
            else -> null
        }
    }

    /** Drop a [BoundAtom] wrapper. */
    private fun unwrapBound(atom: Atom): Atom = if (atom is BoundAtom) atom.atom else atom

    /**
     * Reduce a match TEMPLATE that the space has already substituted the match's bindings into —
     * `(stv (* 0.8 (s-tv (TV (Evaluation …)))) …)` — to its result BAG.
     *
     * The compiled path cannot: a template's pattern variables are captured into the template
     * lambda before the match runs, so a call written over them would receive an unbound
     * `Variable`. Here the term arrives ground and is walked applicatively — arguments first (each
     * may be a bag, so the parent runs once per combination), then one step on the head:
     *
     *  * a compiled function ([invokeMultivaluedRegistry], [invokeScalarRegistry]), preferred over
     *    the space's `=` rules that hold the same clauses;
     *  * otherwise [reduceBag] — space rules, special forms, grounded operators;
     *  * otherwise the term is its own normal form, so a data constructor (`stv`, `Cons`) stays as
     *    written.
     *
     * `quote` is a boundary, as everywhere else: its content is data and is not walked.
     */
    @JvmStatic
    fun reduceTemplateBag(spaceName: String, atom: Atom): List<Atom> = reduceTemplate(spaceName, atom, 0)

    private fun reduceTemplate(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        val inner = unwrapBound(atom)
        if (depth >= MAX_TEMPLATE_DEPTH || inner !is Expression || inner.atoms.isEmpty()) {
            return listOf(inner)
        }
        val head = inner.atoms[0]
        if (opHeadName(head) == QUOTE_HEAD) return listOf(inner)
        // `if` is lazy: only the chosen branch is reduced, or a recursive definition written as a
        // term would never terminate.
        if (opHeadName(head) == SPECIAL_IF && inner.atoms.size == 4) {
            return reduceTemplate(spaceName, inner.atoms[1], depth + 1).flatMap { cond ->
                val branch = if (JettaProgram.isTruthy(unwrapBound(cond))) inner.atoms[2] else inner.atoms[3]
                reduceTemplate(spaceName, branch, depth + 1)
            }
        }
        // Cartesian product of the argument bags, as the compiled `flat-map?` lifts build,
        // capped at MAX_TEMPLATE_BRANCHES.
        var combos: List<List<Atom>> = listOf(emptyList())
        for (arg in inner.atoms.drop(1)) {
            val bag = reduceTemplate(spaceName, arg, depth + 1)
            val next = ArrayList<List<Atom>>(combos.size * bag.size)
            for (prefix in combos) {
                for (value in bag) {
                    if (next.size >= MAX_TEMPLATE_BRANCHES) break
                    next.add(prefix + value)
                }
            }
            combos = next
        }
        val out = ArrayList<Atom>(combos.size)
        for (args in combos) {
            val expr = Expression(listOf(head) + args)
            val bag = invokeMultivaluedRegistry(expr)
            if (bag != null) { out.addAll(bag); continue }
            val value = invokeScalarRegistry(expr)
            if (value != null) { out.add(value); continue }
            // A space rule answers its body, a new term to evaluate. It is walked again from depth
            // 0: the nesting budget bounds one term's shape, not recursion through rules.
            for (r in reduceBag(spaceName, expr)) {
                val body = unwrapBound(r)
                if (body is Expression && body != expr) out.addAll(reduceTemplate(spaceName, body, 0))
                else out.add(r)
            }
        }
        return out
    }

    /**
     * Invoke [expr]'s head as a SINGLE-VALUED compiled function over the already-reduced arguments,
     * or null when it is not one. Preferred over [reduceBag], whose rewrite by the function's
     * clauses is one step, not an evaluation. Unlike [reduceViaRegistry], a primitive result is
     * boxed to an atom rather than declined.
     */
    private fun invokeScalarRegistry(expr: Expression): Atom? {
        val name = opHeadName(Matcher.resolveBinding(expr.atoms[0])) ?: return null
        val entry = JettaLinkRegistry.lookup(name) ?: BuiltinLinks.lookup(name) ?: return null
        if (entry.multivalued) return null
        if (entry.paramTypes.size != expr.atoms.size - 1) return null
        val args = arrayOfNulls<Any?>(expr.atoms.size - 1)
        for (i in 1 until expr.atoms.size) args[i - 1] = expr.atoms[i]
        val result = try {
            JettaLinkRegistry.invoke(entry, args)
        } catch (_: ClassCastException) {
            return null
        } catch (_: NullPointerException) {
            return null
        }
        // A grounded operator answers null for "not computable over these operands".
        if (result == null || result is List<*>) return null
        return unwrapBound(toAtom(result))
    }

    /**
     * Invoke [expr]'s head as a MULTIVALUED compiled function and return its bag, or null when the
     * head is not one (not registered, single-valued, or a different arity — a partial application
     * is not a call). The step reducer declines a bag; a template's argument position takes one.
     * Absorbs the same mis-shaped-argument throws as [reduceViaRegistry].
     */
    private fun invokeMultivaluedRegistry(expr: Expression): List<Atom>? {
        val name = opHeadName(Matcher.resolveBinding(expr.atoms[0])) ?: return null
        val entry = JettaLinkRegistry.lookup(name) ?: BuiltinLinks.lookup(name) ?: return null
        if (!entry.multivalued) return null
        if (entry.paramTypes.size != expr.atoms.size - 1) return null
        val args = arrayOfNulls<Any?>(expr.atoms.size - 1)
        for (i in 1 until expr.atoms.size) args[i - 1] = expr.atoms[i]
        val result = try {
            JettaLinkRegistry.invoke(entry, args)
        } catch (_: ClassCastException) {
            return null
        } catch (_: NullPointerException) {
            return null
        }
        val list = result as? List<*> ?: return null
        return list.map { unwrapBound(toAtom(it)) }
    }


    /**
     * One rewrite step: query the space for `(= expr $r)` and return the
     * substituted `$r` of the first matching rule, or null if no rule applies.
     * Bindings carried on a [BoundAtom] result are installed into the current
     * [Matcher] frame so they propagate upward (the same convention
     * `JettaProgram.matchEval` uses), then the raw atom is unwrapped.
     */
    private fun reduceOnce(spaceName: String, expr: Expression): Atom? {
        if (isRuntimeOwnedHead(expr)) return null
        val r = Variable(REDUCE_VAR)
        val pattern = Expression(listOf(Special(PATTERN_EQ), expr, r))
        val results = JettaProgram.match(spaceName, pattern, r)
        val first = results.firstOrNull()
        if (first != null) {
            return if (first is BoundAtom) {
                Matcher.installBindings(first.bindings)
                first.atom
            } else first
        }
        // A binary `(= a b)` may still be a redex under a reflective rule `(= (= $x $x) T)` once
        // its operands are reduced.
        reduceEqOperands(spaceName, expr)?.let { return it }
        // No space rule applies: fall back to the registry (grounded op / compiled function), so
        // a term produced mid-reduction, like `(+ 2 3)` from `(((curry +) 2) 3)`, evaluates.
        return reduceViaRegistry(expr)
    }

    /**
     * Evaluate `expr` = `(head args…)` by resolving `head` to a registry entry (a grounded
     * operator such as `+`, or a compiled user function) and invoking it — the recursion-step
     * counterpart to [dispatch]'s top-head registry lookup. Returns null (leave inert) when the
     * head is not a registered op/function, the arity mismatches (a partial application like
     * `((curry +) 2)` — no matching entry, stays inert as MeTTa requires), the op is not
     * computable over its operands (a grounded op over non-numbers), or the result is a
     * non-determinism bag (which a single reduction step cannot represent — left inert here).
     */
    private fun reduceViaRegistry(expr: Expression): Atom? {
        val atoms = expr.atoms
        if (atoms.isEmpty()) return null
        val name = opHeadName(Matcher.resolveBinding(atoms[0])) ?: return null
        val entry = JettaLinkRegistry.lookup(name) ?: return null
        if (entry.multivalued) return null
        if (entry.paramTypes.size != atoms.size - 1) return null
        val args = arrayOfNulls<Any?>(atoms.size - 1)
        for (i in 1 until atoms.size) args[i - 1] = atoms[i]
        // A term produced mid-reduction may hand the compiled body an argument shape it cannot take
        // (an unreduced `(+ 1 2)` where a number is expected), which shows only as a throw. Inert
        // is a valid normal form, so absorb exactly those two.
        return try {
            JettaLinkRegistry.invoke(entry, args) as? Atom
        } catch (_: ClassCastException) {
            null
        } catch (_: NullPointerException) {
            null
        }
    }

    /**
     * Reduce the operands of a binary `(= a b)` and, if the reduced `(= a' b')` matches an `=` rule
     * (typically the reflective `(= (= $x $x) T)`), return that rewrite. Returns null (leave
     * `(= a b)` unchanged) when nothing reduces or no rule matches; the unchanged-operands check
     * prevents re-entry.
     */
    private fun reduceEqOperands(spaceName: String, expr: Expression): Atom? {
        val atoms = expr.atoms
        if (atoms.size != 3) return null
        val head = atoms[0]
        if (opHeadName(head) != PATTERN_EQ) return null
        val a = reduceToFixedPoint(spaceName, atoms[1])
        val b = reduceToFixedPoint(spaceName, atoms[2])
        if (a == atoms[1] && b == atoms[2]) return null // neither operand reduced — nothing new
        val reduced = Expression(listOf(head, a, b))
        val r = Variable(REDUCE_VAR)
        val pattern = Expression(listOf(Special(PATTERN_EQ), reduced, r))
        val match = JettaProgram.match(spaceName, pattern, r).firstOrNull() ?: return null
        return if (match is BoundAtom) {
            Matcher.installBindings(match.bindings)
            match.atom
        } else match
    }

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

    /** The name a dispatch head denotes — a Symbol's name or an operator Special's value. */
    private fun opHeadName(head: Any?): String? = when (val h = if (head is BoundAtom) head.atom else head) {
        is Symbol -> h.name
        is Special -> h.value
        else -> null
    }

    private fun buildInertExpression(head: Any?, args: Array<Any?>): Expression {
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(toAtom(head))
        args.forEach { atoms.add(toAtom(it)) }
        return Expression(atoms)
    }

    /**
     * Build the inert form `(name args…)` for the non-reduction fallback emitted by
     * `FunctionEmitter.emitMatch`: when no clause of a compiled function matches, MeTTa leaves the
     * call as its own normal form. Values are wrapped as [buildInertExpression] wraps them, so both
     * inert forms are structurally identical.
     */
    @JvmStatic
    fun nonReduced(name: String, args: Array<Any?>): Expression {
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(Symbol(name))
        args.forEach { atoms.add(toAtom(it)) }
        return Expression(atoms)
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
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(Symbol(name))
        args.forEach { atoms.add(resolveDeep(toAtom(it))) }
        val callExpr = Expression(atoms)
        val r = Variable(REDUCE_VAR)
        val pattern = Expression(listOf(Special(PATTERN_EQ), callExpr, r))
        val results = JettaProgram.match(spaceName, pattern, r)
        return results.ifEmpty { listOf(callExpr) }
    }

    /**
     * The bag of a call whose head has no compiled definition, only rules that reach the space at
     * run time (see `JettaProgram.__reduce`). The rules are asked by unification, as
     * [reduceOrInert] asks them, so a free variable in the call is bound per rule and each answer
     * keeps its branch's bindings — `(get-state (status (Goal $goal)))` over two `status` rules
     * binds `$goal` once per goal. Each rule body is then EVALUATED, which is what a rule answers.
     * No rule: the call is its own normal form.
     */
    @JvmStatic
    fun reduceRuntimeRuleCall(spaceName: String, atom: Atom): List<Atom> {
        val call = resolveDeep(unwrapBound(atom))
        if (call !is Expression || call.atoms.isEmpty()) return listOf(call)
        val r = Variable(REDUCE_VAR)
        val rules = JettaProgram.match(spaceName, Expression(listOf(Special(PATTERN_EQ), call, r)), r)
        if (rules.isEmpty()) return listOf(call)
        return rules.flatMap { rule ->
            val values = reduceTemplate(spaceName, unwrapBound(rule), 0)
            if (rule is BoundAtom) values.map { BoundAtom(unwrapBound(it), rule.bindings) } else values
        }
    }

    /**
     * Resolve every bound variable in [atom], recursing into sub-expressions.
     * [Matcher.resolveBinding] is shallow, but an argument like `(making $y)` may carry a
     * variable bound by an enclosing branch; left unresolved, the lookup would re-bind it freely
     * and drop that constraint. Free variables are left as-is so the lookup can bind them.
     */
    private fun resolveDeep(atom: Atom): Atom = when (val resolved = Matcher.resolveBinding(atom)) {
        is Expression -> Expression(resolved.atoms.map { resolveDeep(it) })
        else -> resolved
    }

    private fun toAtom(value: Any?): Atom = when (value) {
        is Atom -> value
        null -> throw IllegalStateException(
            "JettaCallSite.dispatch received a null arg — call-site emission should always pre-box values"
        )
        else -> Grounded(value)
    }

    /** Mirror of `Predefined.PATTERN` — kept local to avoid a frontend-resolve dependency. */
    private const val PATTERN_EQ = "="
    private const val REDUCE_VAR = "__reduce_r"

    /** The reference interpreter's "no result" symbol — see [reduceToBag]. */
    private const val EMPTY_RESULT = "Empty"

    // Special-form head names, kept local like PATTERN_EQ. `if`/`==` mirror Predefined.IF /
    // Predefined.COND_EQ; `match`/`empty` have no `Predefined` entry.
    private const val SPECIAL_MATCH = "match"
    private const val SPECIAL_EMPTY = "empty"
    private const val SPECIAL_IF = "if"
    private const val SPECIAL_EQ = "=="
    private const val SPECIAL_LET = "let"

    /** The heads [executeSpecialForm] answers itself — see [isRuntimeOwnedHead]. */
    private val RUNTIME_OWNED_HEADS = setOf(SPECIAL_MATCH, SPECIAL_EMPTY, SPECIAL_IF, SPECIAL_EQ, SPECIAL_LET)

    /** hyperon's boolean symbols, produced by the runtime `==` special form. */
    private val TRUE_SYMBOL = Symbol("True")
    private val FALSE_SYMBOL = Symbol("False")

    private val INTERNAL_LOOKUP: MethodHandles.Lookup = MethodHandles.lookup()
}
