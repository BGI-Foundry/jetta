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
 * Runtime dispatcher for `(head args...)` applications where `head` is not a
 * statically-known compiled-function Symbol — i.e. the cases JeTTa's static
 * codegen can't lower to a plain `INVOKESTATIC`. Covers variable-typed heads
 * (`($f x y)` in higher-order MeTTa code), Expression-typed heads (curried
 * `((curry +) 2)`), and any other call shape that escapes static dispatch.
 *
 * Resolution order at [dispatch]:
 *
 *  1. head is a [JettaFunction] (any compiled lambda — produced by the indy
 *     lambda machinery in [JettaLambdaMetafactory]). Invoke `head.apply(args)`.
 *  2. otherwise — treat `(head args...)` as an expression to *evaluate* via the
 *     canonical MeTTa rule `eval(e) = match &self (= e $r) $r`, recursively to a
 *     fixed point (see [reduceToFixedPoint]). This is the "eval-as-runtime" core:
 *     `(= …)` rules stored as space atoms (every `(= lhs rhs)` is also a space
 *     fact — see `FunctionRewriter`) drive reduction by *unification*, so even
 *     free-variable arguments the compiled boolean path can't bind reduce here.
 *  3. if no rule matches, the expression is its own normal form — return the
 *     inert `(head args...)`. Matches the reference interpreter: unresolvable
 *     applications stay data until some other rule pattern-matches them.
 *
 * The space to query is baked into each indy call site at codegen time as a
 * bootstrap static argument (the owning module's space name — the same string
 * convention `JettaProgram.match` already uses), then bound into the dispatch
 * MethodHandle by [bootstrap]. No thread-local "current space" is needed.
 *
 * The bootstrap returns a [ConstantCallSite] — the same dispatcher (specialized
 * only by space name) services every site. Per-site MethodHandle caching and
 * `SwitchPoint` epoch invalidation are later (Phase B) steps.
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
        // A free-variable head reaches dispatch as an UNRESOLVED Variable object: `($x arg…)`
        // where `$x` was bound by an enclosing non-deterministic branch (b3_direct's
        // `($x (green $x))` binds `$x`=Fritz through `(green $x)`'s upward-propagated foliation).
        // Resolve it against the Matcher bindings BEFORE anything else — otherwise the inert form
        // `($x arg…)` is later fed to `reduceToFixedPoint`, where the still-free `$x` makes it a
        // *pattern* that unifies against the space `=` rules (pattern-var `$x` matches ANY rule
        // head → reduces down the wrong rule: `(green $x)` with rule-var `$x`=arg). With the head
        // resolved to its binding (Fritz — a non-function symbol), `(Fritz arg…)` is inert data,
        // its own normal form. A genuinely-free head is returned unchanged (Variable), preserving
        // the prior behaviour. Bindings are `Map<String, Atom>`, so this never yields a
        // JettaFunction; the compiled-lambda case is already handled above.
        val resolvedHead = if (head is Atom) Matcher.resolveBinding(head) else head
        // Compiled-binary variable-head dispatch (P1): when `head` is a Symbol naming a user
        // function of matching arity, LINK against its compiled method via the registry loaded
        // from `.jctx`. This is the AOT counterpart to the JIT-eval path below — it lets
        // `($f x)` reduce (grounded ops run, user fns invoke) in a `jetta` run that has no
        // JitEnv. Registry is empty in the REPL (JitEnv path handles it there), so this is a
        // no-op miss and the existing behaviour is unchanged. Arity mismatch (e.g. currying)
        // is not a P1 case — fall through.
        // Registry dispatch (P1 user fns + P3 grounded ops): resolve the head — a Symbol
        // (user function) or a Special/Symbol operator (`+`/`-`/`*`, applied through a variable
        // head by an interpreter that carries operators as data, `(ev (Bin $op …)) → ($op …)`)
        // — to a MethodHandle and invoke it. This is one indirect call, NOT a per-call operator
        // switch: P2's polymorphic-inline-cache then relinks the site to the resolved handle so
        // HotSpot inlines the hot op near-natively. A grounded op over non-numeric operands
        // returns null (not computable) → fall through to the inert form.
        opHeadName(resolvedHead)?.let { name ->
            JettaLinkRegistry.lookup(name)?.let { entry ->
                if (entry.paramTypes.size == args.size) {
                    val result = JettaLinkRegistry.invoke(entry, args)
                    if (result != null || !entry.groundedOp) return result
                }
            }
        }
        val callExpr = buildInertExpression(resolvedHead, args)
        // When a JIT env is installed (same-JVM: REPL / in-process run), EVALUATE the
        // application by compiling+running it. This is what makes higher-order code like
        // `(= (apply $f $x) ($f $x))` yield a value: `$f` bound to a function-naming Symbol
        // gives `(inc 5)`, which JIT-eval compiles to `INVOKESTATIC inc` and runs — so
        // grounded ops (+, *) evaluate and user functions LINK against their compiled
        // classes, neither of which the space-rule tree-walk below can do. Falls back to
        // rule reduction when no env is present (cross-JVM AOT binary).
        if (JitEnvRegistry.current() != null) {
            val results = JettaJit.eval(callExpr)
            return when (results.size) {
                0 -> callExpr          // produced nothing — leave the application inert
                1 -> results[0]        // the usual single-valued application
                else -> results        // non-deterministic application — return the bag
            }
        }
        // D3 increment D.1 — reduce to a BAG so a special form (`match`/`if`/`==`/`empty`)
        // CONSTRUCTED mid-reduction is EXECUTED, not left inert. For a term that never
        // produces a special form this is exactly `[reduceToFixedPoint(callExpr)]`, so the
        // hot path is byte-identical: size-1 unwraps to the same single Atom as before; only
        // the special-form case yields an empty/multi bag (which the assertion + `flat-map?`
        // layers already consume as non-determinism).
        val bag = reduceToBag(spaceName, callExpr, 0)
        return if (bag.size == 1) bag[0] else bag
    }

    /**
     * Public seam onto the space-rule reducer: rewrite [atom] by the `(= atom $r)` rules of
     * [spaceName] to its normal form. Used by grounded ops that receive an argument codegen
     * could not reduce statically — an application whose head only becomes a rule head at RUN
     * time (`(= (status (Goal lunch-order)) …)` installed by `add-atom`), which therefore
     * reaches the op as inert data. A term with no applicable rule is returned unchanged.
     */
    @JvmStatic
    fun reduce(spaceName: String, atom: Atom): Atom = reduceToFixedPoint(spaceName, atom)

    /**
     * Public seam onto the FULL reducer — [reduceToFixedPoint] plus special-form execution and
     * multi-rule union, i.e. the same evaluator [dispatch] uses, but handed a term rather than a
     * call site and answering with the whole bag. Used where an arbitrary term arrives as data
     * and must be evaluated: a `match` whose TEMPLATE is a bare variable binds it to a rule body
     * (`(if (< 2 0) (- 0 2) (g (+ 1 2)))`) that hyperon evaluates before returning.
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
     * D3 increment D.1 — reduce [atom] to its normal-form BAG, EXECUTING any special form
     * (`match`/`if`/`==`/`empty`) that a rule body constructs mid-reduction rather than
     * leaving it inert (the d4:113 blocker: `(= (= $type T) (match &self (: $x $type) T))`
     * rewrites `(= (Mortal Socrates) T)` to a `(match …)` term that must now be *run*).
     *
     * The single-valued rule/registry reducer ([reduceToFixedPoint]) drives ordinary
     * rewriting; when its normal form is a runtime-constructed special form,
     * [executeSpecialForm] runs it and the resulting bag is threaded — each element reduced
     * again and the results unioned. A NON-special normal form is returned as its own
     * singleton, so a term that never constructs a special form yields exactly
     * `[reduceToFixedPoint(atom)]` — byte-identical to the pre-D.1 dispatch result. [depth]
     * bounds the special-form recursion (the `==`/`empty` guard in the reasoning rule keeps
     * it finite; this is the belt-and-braces backstop).
     *
     * SCOPE (correctness-first): the `=`-rule step stays single-valued (first matching rule),
     * so multiplicity enters ONLY at a `match`'s result bag. Multi-rule union and per-branch
     * binding foliation (d4:131/:164) are a later increment; templates reachable here are
     * ground, so results need no binding install.
     */
    private fun reduceToBag(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        if (depth >= MAX_REDUCTION_STEPS) return listOf(atom)
        // D.1b — multi-rule union. A term matching MORE THAN ONE `(= term $r)` rule reduces via
        // EACH, and hyperon UNIONs the results (d4:131: `(= (Mortal Plato) T)` matches both the
        // direct-match rule → `[]` and the reasoning rule → `[T]`, union `[T]`). The single-valued
        // spine below keeps only the first, so branch here. Fires ONLY on genuine multiplicity;
        // the 0/1-rule common case falls through to the fast, cycle-safe spine unchanged. The
        // rule query honours the ordered-semantics watermark (via JettaProgram.match), so a rule
        // declared below the running `!`-form is invisible and does not widen the branch.
        if (atom is Expression && atom.atoms.isNotEmpty()) {
            val bodies = allRuleBodies(spaceName, atom)
            if (bodies.size > 1) return bodies.flatMap { reduceToBag(spaceName, unwrapBound(it), depth + 1) }
        }
        val nf = reduceToFixedPoint(spaceName, atom)
        // `Empty` is the reference interpreter's marker for "no result", not a symbol that can be
        // a value: its own stdlib defines `(= (empty) Empty)` and reducing to it yields the empty
        // bag. This only started to matter when that library began arriving in the space — a
        // reasoning rule's `(if (== …) (empty) …)` reduced through the rule and handed back the
        // SYMBOL, so a program that must answer `()` answered `(Empty)` instead.
        if (nf is Symbol && nf.name == EMPTY_RESULT) return emptyList()
        val bag = executeSpecialForm(spaceName, nf, depth) ?: return listOf(nf)
        return bag.flatMap { reduceToBag(spaceName, unwrapBound(it), depth + 1) }
    }

    /**
     * Every `(= expr $r)` rule body in the space (the full non-determinism bag), honouring the
     * ordered-semantics watermark. The single-valued [reduceOnce] takes `firstOrNull` of the same
     * query; [reduceToBag] uses this to UNION when more than one rule matches. Each result is a
     * [BoundAtom] carrying its rule's bindings (already substituted into the body).
     */
    private fun allRuleBodies(spaceName: String, expr: Expression): List<Atom> {
        if (isRuntimeOwnedHead(expr)) return emptyList()
        val r = Variable(REDUCE_VAR)
        val pattern = Expression(listOf(Special(PATTERN_EQ), expr, r))
        return JettaProgram.match(spaceName, pattern, r)
    }

    /**
     * Is [expr] headed by a form the RUNTIME implements ([executeSpecialForm])? Then a space `=`
     * rule for it is ignored, and the runtime's own implementation answers.
     *
     * This is the reflective half of the rule `Context.markDefinitionsShadowedByRuntime` already
     * applies at compile time — a definition shadowed by a builtin of the same name is not
     * compiled — and it started to matter when the standard library stopped being copied and
     * became visible through delegation at every watermark. hyperon's library defines
     * `(= (let $pattern $atom $template) (unify $atom $pattern $template Empty))`; taking that
     * rule turned `((lambda $x (+ $x 1)) 2)` into an inert `(unify 2 $x (+ $x 1) Empty)` instead
     * of 3, because the rewrite lands on a minimal-MeTTa operation our reflective reducer does
     * not execute — while `let` itself is one it does. Before delegation this was luck: the
     * library's copy sat past the run's watermark and was invisible.
     */
    private fun isRuntimeOwnedHead(expr: Expression): Boolean =
        opHeadName(expr.atoms.firstOrNull()) in RUNTIME_OWNED_HEADS ||
            // An UNBOUND variable in head position is not an operator to look up: queried as
            // `(= ($a b) $r)` it unifies with EVERY rule of that arity, the library's included,
            // and each result is reduced in turn — exponential, and never what the reference does
            // (`(mid ($a b))` over `(= (mid $x) (let (a b) $x $x))` answers the one `(a b)`; here
            // it ran out of memory). A head BOUND by the time it is reduced has been resolved.
            Matcher.resolveBinding(expr.atoms.firstOrNull() ?: return false) is Variable

    /**
     * D3 increment (a) — RELATIONAL reduction of a compiled function called with a FREE-variable
     * argument, when [name]'s compiled dispatch would mis-handle it. Returns the relational
     * result bag, or null (proceed with the ordinary functional dispatch) when no argument is a
     * bare unbound [Variable].
     *
     * WHY: a compiled multivalued function is a first-match cascade (`(== $arg Socrates) => T`,
     * else the wildcard clause `(Mortal $x)` → `(Human $x)`). A FREE `$x` fails the `== Socrates`
     * equality (a Variable is not equal to Socrates) and is SWALLOWED by the wildcard — so the
     * specific clause that would UNIFY `$x = Socrates` is lost, and only the wildcard branch's
     * value survives (d4:164: `(Mortal $x)` → only `[Plato]`, not `[Socrates, Plato]`). The
     * relational path instead unions over EVERY clause by unification, reducing each recursively,
     * foliating per-branch bindings so `$x` reaches the caller (`(ift (Mortal $x) $x)`).
     *
     * SCOPE: only a BARE free `Variable` argument triggers this (a compound free-var arg like
     * `(making $y)` stays on the existing `reduceOrInert` path — it already works). Codegen emits
     * the call ONLY for functions whose Match mixes a guarded clause with a wildcard clause (the
     * exact wildcard-swallow shape), so a purely-relational function (`(green $x)`, needing
     * applicative argument reduction this reducer does NOT do) is never routed here.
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
     * Reduce [atom] RELATIONALLY to a bag of [BoundAtom]s, each carrying its branch's bindings.
     * At each step: union over ALL `(= atom $r)` rule bodies (by unification, not first-match),
     * recursing into each body under its own pushed [Matcher] frame and [Matcher.foliate]-ing the
     * branch bindings onto every result — the same per-branch isolation `simpleFlatMap` gives a
     * source-level non-deterministic call. A `match`/`if`/`==`/`empty` constructed here is executed
     * ([executeSpecialForm]); a grounded op / compiled fn is finished via the registry; anything
     * else is its own normal form. Does NOT reduce a term's ARGUMENTS applicatively (that is the
     * functional compiled path's job) — hence the narrow codegen trigger above.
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
     * each result — then pop. Mirrors [simpleFlatMap]'s push/installBindings/foliate/pop so the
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
     * Execute a special form PRODUCED mid-reduction, returning its result bag; or null when
     * [atom] is not a runtime-constructed special form (the caller then keeps it as its own
     * singleton — every non-special term stays byte-identical). This is the Tier-2 core of
     * the reflective-`match` plan: a `match`/`if`/`==`/`empty` that only exists because a
     * rule body built it at runtime has no compiled `Match`/`emitIf` node, so it is
     * interpreted here against the live space.
     *
     * Fires ONLY for these heads at their exact arity — a `(match …)`/`(if …)` used as DATA
     * (get-type operands, quoted expected results) never reaches a dispatch normal form.
     */
    private fun executeSpecialForm(spaceName: String, atom: Atom, depth: Int): List<Atom>? {
        val atoms = (atom as? Expression)?.atoms ?: return null
        if (atoms.isEmpty()) return null
        return when (opHeadName(atoms[0])) {
            // (match <space> <pattern> <template>) — run against the live space. `&self`
            // resolves to the running program via JettaProgram.resolveSpaceName (the Symbol
            // reaches it directly). Each result may be a BoundAtom carrying its bindings.
            SPECIAL_MATCH -> if (atoms.size == 4) JettaProgram.match(atoms[1], atoms[2], atoms[3]) else null
            // (empty) — the empty result bag (hyperon's `empty` grounded function).
            SPECIAL_EMPTY -> if (atoms.size == 1) emptyList() else null
            // (if <cond> <then> <else>) — reduce the condition (executing any nested special
            // form, e.g. the `==` guard), pick ONE branch lazily; the caller reduces it.
            SPECIAL_IF -> if (atoms.size == 4) {
                val cond = reduceToBag(spaceName, atoms[1], depth + 1).firstOrNull()
                listOf(if (cond != null && JettaProgram.isTruthy(cond)) atoms[2] else atoms[3])
            } else null
            // (== a b) — structural equality of the reduced operands (the reasoning rule's
            // loop guard `(if (== $cause $type) (empty) …)`); yields the True/False symbols.
            SPECIAL_EQ -> if (atoms.size == 3) {
                val a = reduceToBag(spaceName, atoms[1], depth + 1).firstOrNull() ?: atoms[1]
                val b = reduceToBag(spaceName, atoms[2], depth + 1).firstOrNull() ?: atoms[2]
                listOf(if (a == b) TRUE_SYMBOL else FALSE_SYMBOL)
            } else null
            // (let <pattern> <value> <body>) — a `let` CONSTRUCTED at run time. A source-level one
            // never reaches here: `LetRewriter` lowers it onto a lambda application or `letMatch`
            // at compile time. But a rule BODY can build one, which is how the reference defines
            // `lambda` — `(= ((lambda $var $body) $arg) (let $var $arg $body))` — so
            // `((lambda $x (+ $x 1)) 2)` rewrites to `(let $x 2 (+ $x 1))` and that term now has
            // to be run. Evaluate the value, unify the pattern against each result, and hand back
            // the body with the bindings substituted; the caller reduces it further. A value that
            // does not unify contributes nothing, exactly as `letMatch` does for a failed pattern.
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

    /** Drop a [BoundAtom] wrapper (templates reachable in [reduceToBag] are already ground). */
    private fun unwrapBound(atom: Atom): Atom = if (atom is BoundAtom) atom.atom else atom

    /**
     * Reduce a match TEMPLATE that the space has already substituted the match's bindings into —
     * `(stv (* 0.8 (s-tv (TV (Evaluation …)))) …)` — to its result BAG.
     *
     * The compiled path cannot do this one. A template is compiled as DATA with only the calls it
     * can prove reducible evaluated in place, and its pattern variables are not values at all:
     * they are captured into the template lambda when it is CREATED, which is before the match has
     * run, so a call written over them receives an unbound `Variable` (c3's `(TV $y)` matched every
     * `.tv` fact in the space). Here the whole term arrives ground, and one applicative walk
     * answers it: reduce the ARGUMENTS first — each may itself be a bag, so the parent runs once
     * per combination — then take one step on the head. That step is:
     *
     *  * a MULTIVALUED compiled function, whose bag IS the result ([invokeMultivaluedRegistry]).
     *    Preferred over the `=`-rules in the space, which hold the same function's clauses and
     *    would re-derive it interpretively;
     *  * otherwise [reduceBag] — space rules, runtime-constructed special forms, and the registry
     *    (a single-valued compiled function, or a grounded operator such as `*`);
     *  * otherwise the term is its own normal form. A data constructor (`stv`, `Cons`) has no rule
     *    and no registry entry, so it stays exactly as written — which is what makes this safe to
     *    run over a template that is mostly data.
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
        // `if` is lazy here as everywhere: only the chosen branch is reduced. Reducing both first
        // is wrong for an effect and never terminates for a recursive definition written as a term
        // (`(if (== $n 0) 1 (* $n (fac (- $n 1))))` handed to a held `Expression` parameter).
        if (opHeadName(head) == SPECIAL_IF && inner.atoms.size == 4) {
            return reduceTemplate(spaceName, inner.atoms[1], depth + 1).flatMap { cond ->
                val branch = if (JettaProgram.isTruthy(unwrapBound(cond))) inner.atoms[2] else inner.atoms[3]
                reduceTemplate(spaceName, branch, depth + 1)
            }
        }
        // Argument bags, crossed: `(f (a) (b))` where both reduce to two values runs `f` four
        // times, the same product the compiled `flat-map?` lifts build. Bounded, because a
        // template that forks unboundedly is a runaway, not an answer.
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
            // A space rule answers its BODY, which is a new term to evaluate, not a value: over
            // `(= (fib $N) (if (< $N 2) $N (+ (fib (- $N 1)) (fib (- $N 2)))))` one step leaves
            // `(+ (fib 14) (fib 13))`. Reduced again from depth 0 — the nesting budget is about
            // the shape of ONE term, and a recursion through rules is the program's own, bounded
            // like any other by its stack.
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
     * or null when it is not one. Preferred over [reduceBag] for the same reason the multivalued
     * twin is: the space holds the same function's clauses, and rewriting by them is one step, not
     * an evaluation — `(fac 2)` came back as `(* 2 (fac (- 2 1)))`. Unlike [reduceViaRegistry] a
     * primitive result (`int`) is a value here, boxed to an atom, not a reason to decline.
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
        // A grounded operator answers null for "not computable over these operands" — leave it to
        // the step reducer, as [reduceViaRegistry] does.
        if (result == null || result is List<*>) return null
        return unwrapBound(toAtom(result))
    }

    /**
     * Invoke [expr]'s head as a MULTIVALUED compiled function and return its bag, or null when the
     * head is not one (not registered, single-valued, or a different arity — a partial application
     * is not a call). The single-valued twin is [reduceViaRegistry], which [reduceBag] reaches;
     * this exists because a bag cannot be the value of one reduction STEP, so the step-based
     * reducer declines it, while a template's argument position takes a bag quite happily.
     *
     * The same two throws [reduceViaRegistry] absorbs are absorbed here, for the same reason: a
     * term built at run time may hand the compiled body a shape it cannot take, and inert is
     * always a valid MeTTa normal form.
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
        // D3 increment C — `=`-as-reducible-head. A binary `(= a b)` that no direct `(= (= a b)
        // $r)` rule rewrote may still be a redex under a reflective rule `(= (= $x $x) T)`, which
        // needs its OPERANDS reduced applicatively first (`(= S (HumansAreMortal SocratesIsHuman))`
        // → `(= S S)` → T). Try that here. The reduced form is committed ONLY when it matches a
        // rule; otherwise this returns null and the expression stays inert UNCHANGED (its own
        // normal form) — so a program without such a rule is byte-identical.
        reduceEqOperands(spaceName, expr)?.let { return it }
        // D3 increment A — unified reducer: when NO space `(= expr $r)` rule applies, fall
        // back to the registry (grounded op / compiled user fn), exactly as [dispatch] does
        // for the TOP head. This is what makes a term PRODUCED mid-reduction reduce further:
        // `(((curry +) 2) 3)` rewrites (via the space rule) to `(+ 2 3)`, which has no `(=
        // (+ 2 3) $r)` fact — here the registry computes the grounded `+` → `5`. Reached only
        // on the space-rule miss, so the hot symbolic/backchain path (where a rule always
        // matches) stays byte-identical; the previously-dead-end miss now evaluates.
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
        // Speculative: this term was PRODUCED mid-reduction, so its arguments may be shapes the
        // compiled body cannot take — `(g (+ 1 2))`, where `g`'s body unwraps its parameter as a
        // Grounded number and the argument is still an unreduced application. That is the same
        // "not computable over its operands" case the arity and grounded-op checks above already
        // answer with `null` (leave inert); a mis-shaped argument only announces itself by
        // throwing. Inert is always a valid MeTTa normal form, so absorb exactly those two.
        return try {
            JettaLinkRegistry.invoke(entry, args) as? Atom
        } catch (_: ClassCastException) {
            null
        } catch (_: NullPointerException) {
            null
        }
    }

    /**
     * Increment C — reduce the operands of a binary `(= a b)` applicatively and, if the reduced
     * `(= a' b')` matches an `=`-rule (typically the reflective `(= (= $x $x) T)`), return that
     * rewrite. Only fires for a `=`-headed 2-operand expression; returns null (leave `(= a b)`
     * inert UNCHANGED) when nothing reduces or the reduced form matches no rule, so a program
     * without a reflective `=`-rule is byte-identical. Termination: operands are reduced to a
     * fixed point (its own budget + cycle guard) and the `unchanged` guard prevents re-entry.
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
     * Build the inert (non-reduced) form `(name args…)` for the **non-reduction
     * fallback** emitted by `FunctionEmitter.emitMatch`: when a compiled
     * equality-dispatch function is called and *no clause head matched* (every
     * guarded branch's guard failed), MeTTa leaves the expression unreduced as
     * its own normal form rather than yielding an empty result. The head is a
     * named [Symbol] (the [net.singularity.jetta.compiler.frontend.ir.FunctionDefinition]);
     * args are the runtime parameter values, already `Matcher.resolveBinding`-resolved
     * (Atom params) or boxed (primitive params) at the call site — [toAtom] wraps
     * any still-unboxed value in [Grounded], exactly as the dynamic-dispatch
     * [buildInertExpression] does, so both inert forms are structurally identical.
     */
    @JvmStatic
    fun nonReduced(name: String, args: Array<Any?>): Expression {
        val atoms = ArrayList<Atom>(args.size + 1)
        atoms.add(Symbol(name))
        args.forEach { atoms.add(toAtom(it)) }
        return Expression(atoms)
    }

    /**
     * Tier-0 dynamic fallback for COMPILED equality dispatch (the partial-eval
     * residual the AOT `==`-path can't handle). Used by the non-reduction fallback
     * in `FunctionEmitter.emitMatch`: when every compiled clause guard fails,
     * before declaring `(name args…)` non-reducible we try the canonical MeTTa rule
     * lookup `(= (name args…) $r)` by *unification* against the space. This binds
     * free-variable arguments the boolean `==`-dispatch cannot bind backward (e.g.
     * `(prevents (making $y) (making (air wet)))` unifies `$y = (air dry)` against
     * the fact rule) and returns the FULL non-determinism bag of matching `$r`s —
     * each still a `BoundAtom` carrying its own bindings, so the surrounding
     * `flat-map?`/`map?` (simpleFlatMap/simpleMap) foliates them per branch exactly
     * as for any other match result. Only when no rule unifies do we emit the inert
     * `(name args…)` — true non-reduction (its own normal form).
     *
     * Shares one resolution semantics with [reduceOnce]/[dispatch]; a future JIT
     * tier specializes the hot lookups but plugs into this same seam.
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
     * [Matcher.resolveBinding] is shallow (a top-level [Variable] only), but a
     * call argument is typically a compound like `(making $y)` whose variable is
     * bound by an *enclosing* non-deterministic branch (the cross-conjunct binding
     * in a deduction: `$y` produced by the outer `(makes $z $y)`, consumed by the
     * inner `(prevents (making $y) …)`). Without deep resolution the unification
     * lookup in [reduceOrInert] would see `$y` still free and re-bind it freely,
     * dropping the cross-branch constraint. Free (unbound) variables are left as-is
     * so the lookup can bind them.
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

    // D3 increment D.1 — special-form head names (mirror `Predefined`, kept local by the
    // same convention as PATTERN_EQ). `match`/`empty` have no `Predefined` entry (they are
    // compiled specially in the frontend); `if`/`==` mirror Predefined.IF / Predefined.COND_EQ.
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
