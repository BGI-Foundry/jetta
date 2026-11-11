package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.Matcher
import net.singularity.jetta.runtime.Spaces

/**
 * The runtime evaluator: what partial evaluation left for run time — a term built as data, a head
 * known only when the call runs, a rule that reaches the space while the program runs. Compiled
 * code enters through [JettaCallSite] (call sites the compiler emits) and through the builtins that
 * evaluate a term ([Spaces.matchReduceDeep], `Evaluation.__force`, `Evaluation.__reduce`, …).
 *
 * Three strategies, still separate:
 *  * [reduceBag] — rule first: the term is rewritten by the space's `(= term $r)` rules to a normal
 *    form, a runtime-built special form is executed ([executeSpecialForm]);
 *  * [reduceTemplateBag] — applicative: arguments first, then one step on the head;
 *  * [reduceRelational] — union over every rule by unification, each branch with its own bindings.
 *
 * Every step asks the same two questions of a head: is it a compiled function or grounded operator
 * of this arity ([linkedEntry]), and is it a form the runtime executes itself ([SPECIAL_FORMS]).
 */
internal object Evaluator {

    /** Reduction budget — guards against non-terminating rule cycles like `(= (foo) (foo))`. */
    private const val MAX_REDUCTION_STEPS = 1024

    /** Nesting budget for [reduceTemplateBag]'s applicative walk, and a cap on how far one
     *  template may fork. A template is a written term, so both are far above anything real. */
    private const val MAX_TEMPLATE_DEPTH = 64
    private const val MAX_TEMPLATE_BRANCHES = 1024

    // --- heads -------------------------------------------------------------------------------

    /** The name a head denotes — a Symbol's name or an operator Special's value. */
    fun opHeadName(head: Any?): String? = when (val h = head.bare()) {
        is Symbol -> h.name
        is Special -> h.value
        else -> null
    }

    /**
     * The compiled function or grounded operator [name] links to when applied to [arity] arguments,
     * or null. The program's linker table (loaded from `.jctx`, with the grounded operators seeded)
     * is asked first; [builtins] also admits the runtime builtins ([BuiltinLinks]) — the same tables
     * the compiler resolves against. A name linked at another arity is a partial application: null.
     */
    fun linkedEntry(name: String, arity: Int, builtins: Boolean): JettaLinkRegistry.Entry? {
        val entry = JettaLinkRegistry.lookup(name)
            ?: (if (builtins) BuiltinLinks.lookup(name) else null)
            ?: return null
        return entry.takeIf { it.paramTypes.size == arity }
    }

    /**
     * Is [expr] headed by a form the runtime implements ([executeSpecialForm])? Then a space `=`
     * rule for it is ignored and the runtime's implementation answers — the run-time half of
     * `Context.markDefinitionsShadowedByRuntime`. E.g. the stdlib's
     * `(= (let $pattern $atom $template) (unify …))` would rewrite `let` onto a minimal-MeTTa
     * `unify` this reducer does not execute.
     */
    private fun isRuntimeOwnedHead(expr: Expression): Boolean =
        opHeadName(expr.atoms.firstOrNull()) in SPECIAL_FORMS ||
            // An unbound variable head is not an operator: queried as `(= ($a b) $r)` it unifies
            // with every rule of that arity, each reduced in turn — exponential, and not what the
            // reference does.
            Matcher.resolveBinding(expr.atoms.firstOrNull() ?: return false) is Variable

    // --- rule first ----------------------------------------------------------------------------

    /**
     * Rewrite [atom] by the `(= atom $r)` rules of [spaceName] to its normal form. Used by grounded
     * ops whose argument arrived inert because its head became a rule head only at run time
     * (a rule installed by `add-atom`). A term with no applicable rule is returned unchanged.
     */
    fun reduce(spaceName: String, atom: Atom): Atom {
        if (ResidualStats.enabled) ResidualStats.hit("reduce", atom)
        return reduceToFixedPoint(spaceName, atom)
    }

    /**
     * Evaluate [atom] with the full rule-first reducer (rules, special forms, multi-rule union) and
     * answer the whole bag. Used where a term arrives as data and must be evaluated, e.g. a `match`
     * whose template is a bare variable bound to a rule body, which hyperon evaluates before
     * returning.
     */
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
            groundedValue(atom)?.let { return listOf(it) }
            val bodies = allRuleBodies(spaceName, atom)
            if (bodies.size > 1) return bodies.flatMap { reduceToBag(spaceName, it.bare(), depth + 1) }
        }
        val nf = reduceToFixedPoint(spaceName, atom)
        // `Empty` is the reference interpreter's marker for "no result", not a symbol that can be
        // a value: its own stdlib defines `(= (empty) Empty)`, and reducing to it yields the empty
        // bag.
        if (nf is Symbol && nf.name == EMPTY_RESULT) return emptyList()
        val bag = executeSpecialForm(spaceName, nf, depth) ?: return listOf(nf)
        return bag.flatMap { reduceToBag(spaceName, it.bare(), depth + 1) }
    }

    /**
     * One rewrite step: query the space for `(= expr $r)` and return the
     * substituted `$r` of the first matching rule, or null if no rule applies.
     * Bindings carried on a [BoundAtom] result are installed into the current
     * [Matcher] frame so they propagate upward (the same convention
     * `Spaces.matchEval` uses), then the raw atom is unwrapped.
     */
    private fun reduceOnce(spaceName: String, expr: Expression): Atom? {
        groundedValue(expr)?.let { return it }
        if (isRuntimeOwnedHead(expr)) return null
        ruleBodies(spaceName, expr).firstOrNull()?.let { return adoptBindings(it) }
        // A binary `(= a b)` may still be a redex under a reflective rule `(= (= $x $x) T)` once
        // its operands are reduced.
        reduceEqOperands(spaceName, expr)?.let { return it }
        // No space rule applies: fall back to the registry (grounded op / compiled function), so
        // a term produced mid-reduction, like `(+ 2 3)` from `(((curry +) 2) 3)`, evaluates.
        return reduceViaRegistry(expr)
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
        if (opHeadName(head) != Predefined.PATTERN) return null
        val a = reduceToFixedPoint(spaceName, atoms[1])
        val b = reduceToFixedPoint(spaceName, atoms[2])
        if (a == atoms[1] && b == atoms[2]) return null // neither operand reduced — nothing new
        return ruleBodies(spaceName, Expression(listOf(head, a, b))).firstOrNull()?.let { adoptBindings(it) }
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
            SPECIAL_MATCH -> if (atoms.size == 4) Spaces.match(atoms[1], atoms[2], atoms[3]) else null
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
                    if (TypeEngine.unify(atoms[1], value.bare(), s)) {
                        TypeEngine.resolve(atoms[3], s)
                    } else null
                }
            } else null
            else -> null
        }
    }

    // --- relational ----------------------------------------------------------------------------

    /**
     * Reduce [call] relationally to a bag of [BoundAtom]s, each carrying its branch's bindings:
     * union over all `(= call $r)` rule bodies by unification, each reduced under its own
     * [Matcher] frame ([foliateBranches]). A constructed special form is executed; a grounded op
     * or compiled function is finished via the registry; anything else is its own normal form.
     * Arguments are not reduced applicatively.
     */
    fun reduceRelational(spaceName: String, call: Expression): List<Atom> = reduceRelationalBag(spaceName, call, 0)

    private fun reduceRelationalBag(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        if (depth >= MAX_REDUCTION_STEPS) return listOf(atom)
        if (atom is Expression && atom.atoms.isNotEmpty()) {
            groundedValue(atom)?.let { return listOf(it) }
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
     * For each branch [sources] (a match/rule result, possibly a [BoundAtom]): push a frame, install
     * its bindings, reduce it relationally one level deeper, and foliate the frame's bindings onto
     * each result — then pop. Mirrors `simpleFlatMap`'s push/installBindings/foliate/pop so the
     * per-branch bindings survive to the caller and sibling branches stay isolated.
     */
    private fun foliateBranches(spaceName: String, sources: List<Atom>, depth: Int): List<Atom> {
        val out = ArrayList<Atom>()
        for (source in sources) {
            Matcher.push()
            try {
                for (res in reduceRelationalBag(spaceName, adoptBindings(source), depth + 1)) {
                    (Matcher.foliate(res) as? Atom)?.let { out.add(it) }
                }
            } finally {
                Matcher.pop()
            }
        }
        return out
    }

    // --- applicative ---------------------------------------------------------------------------

    /**
     * Reduce a match TEMPLATE that the space has already substituted the match's bindings into —
     * `(stv (* 0.8 (s-tv (TV (Evaluation …)))) …)` — to its result BAG.
     *
     * The compiled path cannot: a template's pattern variables are captured into the template
     * lambda before the match runs, so a call written over them would receive an unbound
     * `Variable`. Here the term arrives ground and is walked applicatively — arguments first (each
     * may be a bag, so the parent runs once per combination), then one step on the head:
     *
     *  * a compiled function ([invokeMultivalued], [invokeScalar]), preferred over the space's `=`
     *    rules that hold the same clauses;
     *  * otherwise [reduceBag] — space rules, special forms, grounded operators;
     *  * otherwise the term is its own normal form, so a data constructor (`stv`, `Cons`) stays as
     *    written.
     *
     * `quote` is a boundary, as everywhere else: its content is data and is not walked.
     */
    fun reduceTemplateBag(spaceName: String, atom: Atom): List<Atom> = reduceTemplate(spaceName, atom, 0)

    private fun reduceTemplate(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        val inner = atom.bare()
        if (depth >= MAX_TEMPLATE_DEPTH || inner !is Expression || inner.atoms.isEmpty()) {
            return listOf(inner)
        }
        val head = inner.atoms[0]
        if (opHeadName(head) == Predefined.QUOTE) return listOf(inner)
        // `if` is lazy: only the chosen branch is reduced, or a recursive definition written as a
        // term would never terminate.
        if (opHeadName(head) == SPECIAL_IF && inner.atoms.size == 4) {
            return reduceTemplate(spaceName, inner.atoms[1], depth + 1).flatMap { cond ->
                val branch = if (JettaProgram.isTruthy(cond.bare())) inner.atoms[2] else inner.atoms[3]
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
            val bag = invokeMultivalued(expr)
            if (bag != null) { out.addAll(bag); continue }
            val value = invokeScalar(expr)
            if (value != null) { out.add(value); continue }
            // A space rule answers its body, a new term to evaluate. It is walked again from depth
            // 0: the nesting budget bounds one term's shape, not recursion through rules.
            for (r in reduceBag(spaceName, expr)) {
                val body = r.bare()
                if (body is Expression && body != expr) out.addAll(reduceTemplate(spaceName, body, 0))
                else out.add(r)
            }
        }
        return out
    }

    /**
     * The bag of a call whose head has no compiled definition, only rules that reach the space at
     * run time (see `Evaluation.__reduce`). The rules are asked by unification, as
     * `JettaCallSite.reduceOrInert` asks them, so a free variable in the call is bound per rule and
     * each answer keeps its branch's bindings — `(get-state (status (Goal $goal)))` over two
     * `status` rules binds `$goal` once per goal. Each rule body is then EVALUATED, which is what a
     * rule answers. No rule: the call is its own normal form.
     */
    fun reduceRuntimeRuleCall(spaceName: String, atom: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("__reduce", atom)
        val call = Matcher.resolveDeep(atom.bare())
        if (call !is Expression || call.atoms.isEmpty()) return listOf(call)
        val rules = ruleBodies(spaceName, call)
        if (rules.isEmpty()) return listOf(call)
        return rules.flatMap { rule ->
            val values = reduceTemplate(spaceName, rule.bare(), 0)
            if (rule is BoundAtom) values.map { BoundAtom(it.bare(), rule.bindings) } else values
        }
    }

    // --- one step on a linked head -------------------------------------------------------------

    /**
     * The value of a grounded operator (`+`, `<`, …) applied to operands it can compute over, or
     * null. Asked before any `=` rule: in the reference the operator answers and a rule for the
     * same term is never consulted — `(= (+ 1 1) 3)` leaves `(+ 1 1)` at 2.
     */
    private fun groundedValue(expr: Expression): Atom? {
        val name = opHeadName(expr.atoms[0]) ?: return null
        val entry = linkedEntry(name, expr.atoms.size - 1, builtins = false) ?: return null
        if (!entry.groundedOp) return null
        return JettaLinkRegistry.invoke(entry, Array(expr.atoms.size - 1) { expr.atoms[it + 1] }) as? Atom
    }

    /**
     * Evaluate `expr` = `(head args…)` by resolving `head` to a registry entry (a grounded
     * operator such as `+`, or a compiled user function) and invoking it — the recursion-step
     * counterpart to the registry lookup of `JettaCallSite.dispatch`. Returns null (leave inert)
     * when the head is not a registered op/function, the arity mismatches (a partial application
     * like `((curry +) 2)` — no matching entry, stays inert as MeTTa requires), the op is not
     * computable over its operands (a grounded op over non-numbers), or the result is a
     * non-determinism bag (which a single reduction step cannot represent — left inert here).
     */
    private fun reduceViaRegistry(expr: Expression): Atom? =
        invokeLinked(expr, multivalued = false, builtins = false) as? Atom

    /**
     * Invoke [expr]'s head as a SINGLE-VALUED compiled function over the already-reduced arguments,
     * or null when it is not one. Preferred over [reduceBag], whose rewrite by the function's
     * clauses is one step, not an evaluation. Unlike [reduceViaRegistry], a primitive result is
     * boxed to an atom rather than declined.
     */
    private fun invokeScalar(expr: Expression): Atom? {
        val result = invokeLinked(expr, multivalued = false, builtins = true)
        // A grounded operator answers null for "not computable over these operands".
        if (result == null || result is List<*>) return null
        return toAtom(result).bare()
    }

    /**
     * Invoke [expr]'s head as a MULTIVALUED compiled function and return its bag, or null when the
     * head is not one (not registered, single-valued, or a different arity — a partial application
     * is not a call). The step reducer declines a bag; a template's argument position takes one.
     * Absorbs the same mis-shaped-argument throws as [invokeLinked].
     */
    private fun invokeMultivalued(expr: Expression): List<Atom>? {
        val list = invokeLinked(expr, multivalued = true, builtins = true) as? List<*> ?: return null
        return list.map { toAtom(it).bare() }
    }

    /**
     * Invoke [expr]'s head over its arguments as they are, when it is [linkedEntry] of the given
     * valuedness. Answers null when the head is no such function.
     *
     * A term produced mid-reduction may hand the compiled body an argument shape it cannot take
     * (an unreduced `(+ 1 2)` where a number is expected), which shows only as a throw. Inert is a
     * valid normal form, so exactly those two are absorbed as null.
     */
    private fun invokeLinked(expr: Expression, multivalued: Boolean, builtins: Boolean): Any? {
        val atoms = expr.atoms
        if (atoms.isEmpty()) return null
        val name = opHeadName(Matcher.resolveBinding(atoms[0])) ?: return null
        val entry = linkedEntry(name, atoms.size - 1, builtins) ?: return null
        if (entry.multivalued != multivalued) return null
        val args = Array<Any?>(atoms.size - 1) { atoms[it + 1] }
        return try {
            JettaLinkRegistry.invoke(entry, args)
        } catch (_: ClassCastException) {
            null
        } catch (_: NullPointerException) {
            null
        }
    }

    // --- the space's rules ---------------------------------------------------------------------

    /**
     * Every `(= expr $r)` rule body in the space, honouring the ordered-semantics watermark, unless
     * the runtime owns the head. Each result is a [BoundAtom] carrying its rule's bindings (already
     * substituted into the body).
     */
    private fun allRuleBodies(spaceName: String, expr: Expression): List<Atom> =
        if (isRuntimeOwnedHead(expr)) emptyList() else ruleBodies(spaceName, expr)

    /** The space's answer to `(= call $r)`: every rule body [call] unifies with, as [allRuleBodies]. */
    fun ruleBodies(spaceName: String, call: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("  rule-query", call)
        val r = Variable(REDUCE_VAR)
        return Spaces.match(spaceName, Expression(listOf(Special(Predefined.PATTERN), call, r)), r)
    }

    /** Install the bindings a [BoundAtom] rule body carries into the current frame; answer the body. */
    private fun adoptBindings(body: Atom): Atom =
        if (body is BoundAtom) {
            Matcher.installBindings(body.bindings)
            body.atom
        } else body

    /** A call-site value as an atom: a primitive is wrapped as [Grounded]. */
    fun toAtom(value: Any?): Atom = when (value) {
        is Atom -> value
        null -> throw IllegalStateException(
            "a null call-site value — call-site emission should always pre-box values"
        )
        else -> Grounded(value)
    }

    private const val REDUCE_VAR = "__reduce_r"

    /** The reference interpreter's "no result" symbol — see [reduceToBag]. */
    private const val EMPTY_RESULT = "Empty"

    // Special-form head names. `if`/`==` mirror Predefined.IF / Predefined.COND_EQ; `match`/`empty`
    // have no `Predefined` entry.
    private const val SPECIAL_MATCH = "match"
    private const val SPECIAL_EMPTY = "empty"
    private const val SPECIAL_IF = "if"
    private const val SPECIAL_EQ = "=="
    private const val SPECIAL_LET = "let"

    /** The heads [executeSpecialForm] answers itself — see [isRuntimeOwnedHead]. */
    private val SPECIAL_FORMS = setOf(SPECIAL_MATCH, SPECIAL_EMPTY, SPECIAL_IF, SPECIAL_EQ, SPECIAL_LET)

    /** hyperon's boolean symbols, produced by the runtime `==` special form. */
    private val TRUE_SYMBOL = Symbol("True")
    private val FALSE_SYMBOL = Symbol("False")
}
