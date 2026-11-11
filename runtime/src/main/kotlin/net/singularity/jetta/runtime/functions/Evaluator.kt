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
import net.singularity.jetta.runtime.TypeChecks
import net.singularity.jetta.runtime.Matcher
import net.singularity.jetta.runtime.Spaces

/**
 * The runtime evaluator: what partial evaluation left for run time — a term built as data, a head
 * known only when the call runs, a rule that reaches the space while the program runs. Compiled
 * code enters through [JettaCallSite] (call sites the compiler emits) and through the builtins that
 * evaluate a term ([Spaces.matchReduceDeep], `Evaluation.__force`, `Evaluation.__reduce`, …).
 *
 * Two strategies:
 *  * [evaluate] / [evaluateCall] — applicative, as the reference evaluates: arguments first, then
 *    one step on the head, whose answer is evaluated again;
 *  * [reduceRelational] — union over every rule by unification, each branch with its own bindings,
 *    for a compiled function called with a free variable.
 *
 * Every step asks the same two questions of a head: is it a compiled function or grounded operator
 * of this arity ([linkedEntry]), and is it a form the runtime executes itself ([SPECIAL_FORMS]).
 */
internal object Evaluator {

    /**
     * Evaluation budget: nesting of a term plus steps through rules. Guards against a rule cycle
     * longer than one step, `(= (a) (b)) (= (b) (a))`; the term reached is answered inert.
     */
    private const val MAX_DEPTH = 1024

    private const val GET_TYPE = "get-type"

    /** A cap on how far one term's argument bags may fork. */
    private const val MAX_BRANCHES = 1024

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
        if (entry.paramTypes.size != arity) return null
        // A module's function answers only where the module is visible: `g` of a module imported
        // into `&m` does not reduce `(g 3)` evaluated in `&self` (the compiler applies the same rule
        // to each `!`-run, by the imports above it).
        val owner = entry.owner ?: return entry
        return entry.takeIf { Spaces.sees(JettaProgram.selfSpaceName, owner) }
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

    // --- evaluation ----------------------------------------------------------------------------

    /**
     * Evaluate [atom] to its result bag, as the reference does: a runtime special form
     * (`match`/`if`/`let`/`==`/`empty`) is executed with its own evaluation order, `quote` is a
     * boundary, and any other application has its arguments evaluated first (each may be a bag,
     * so the call runs once per combination) and then takes one step on its head ([evaluateCall]).
     *
     * Used for a term that arrives as data and must be evaluated: a `match` template or a rule body
     * the space returned, a held argument (`__force`).
     */
    fun evaluate(spaceName: String, atom: Atom): List<Atom> = evalTerm(spaceName, atom, 0)

    /**
     * One step on the head of [call], whose arguments are already values, then evaluation of what
     * the step answers:
     *  * a grounded operator over computable operands, or a compiled function, answers its value;
     *  * a runtime special form is executed;
     *  * otherwise every `(= call $r)` rule answers (a union, as in the reference), each body
     *    evaluated in turn with its rule's bindings kept on the result;
     *  * no rule: the call is its own normal form, so a data constructor stays as written.
     *
     * Entered directly by `JettaCallSite.dispatch` and `Evaluation.__reduce`, whose arguments the
     * compiled caller has evaluated.
     */
    fun evaluateCall(spaceName: String, call: Expression): List<Atom> = evalCall(spaceName, call, 0)

    /**
     * [evaluate], for a caller that wants one normal form: the single answer, or [atom] itself when
     * there is none or several. Used by `States` to reach a state cell addressed by a term a rule
     * installed at run time rewrites to it.
     */
    fun reduce(spaceName: String, atom: Atom): Atom {
        if (ResidualStats.enabled) ResidualStats.hit("reduce", atom)
        return evaluate(spaceName, atom).singleOrNull() ?: atom
    }

    private fun evalTerm(spaceName: String, atom: Atom, depth: Int): List<Atom> {
        val inner = atom.bare()
        if (depth >= MAX_DEPTH || inner !is Expression || inner.atoms.isEmpty()) return listOf(inner)
        if (opHeadName(inner.atoms[0]) == Predefined.QUOTE) return listOf(inner)
        // `(get-type X SPACE)`, the space-scoped flavour the reference's grounded `get-type` accepts
        // when it is called directly (`(eval (get-type $atom $space))` in the stdlib's `type-cast`).
        if (opHeadName(inner.atoms[0]) == GET_TYPE && inner.atoms.size == 3) {
            return TypeChecks.getTypesIn(inner.atoms[2], inner.atoms[1])
        }
        executeSpecialForm(spaceName, inner, depth)?.let { produced ->
            return produced.flatMap { evalTerm(spaceName, it, depth + 1) }
        }
        // Cartesian product of the argument bags, as the compiled `flat-map?` lifts build,
        // capped at MAX_BRANCHES.
        var combos: List<List<Atom>> = listOf(emptyList())
        for (arg in inner.atoms.drop(1)) {
            val bag = evalTerm(spaceName, arg, depth + 1)
            val next = ArrayList<List<Atom>>(combos.size * bag.size)
            for (prefix in combos) {
                for (value in bag) {
                    if (next.size >= MAX_BRANCHES) break
                    next.add(prefix + value)
                }
            }
            combos = next
        }
        val head = inner.atoms[0]
        return combos.flatMap { args -> evalCall(spaceName, Expression(listOf(head) + args), depth) }
    }

    private fun evalCall(spaceName: String, call: Expression, depth: Int): List<Atom> {
        if (depth >= MAX_DEPTH || call.atoms.isEmpty()) return listOf(call)
        groundedValue(call)?.let { return listOf(it) }
        invokeMultivalued(call)?.let { return it }
        invokeScalar(call)?.let { return listOf(it) }
        executeSpecialForm(spaceName, call, depth)?.let { produced ->
            return produced.flatMap { evalTerm(spaceName, it, depth + 1) }
        }
        val rules = allRuleBodies(spaceName, call)
        if (rules.isEmpty()) return listOf(call)
        return rules.flatMap { rule ->
            val body = rule.bare()
            // `Empty` is the reference interpreter's marker for "no result", not a value: its own
            // stdlib defines `(= (empty) Empty)`.
            if (body is Symbol && body.name == EMPTY_RESULT) return@flatMap emptyList()
            // A rule that answers the call itself, `(= (foo) (foo))`: a symbolic fixed point.
            if (body == call) return@flatMap listOf(rule)
            val values = evalTerm(spaceName, body, depth + 1)
            if (rule is BoundAtom) values.map { BoundAtom(it.bare(), rule.bindings) } else values
        }
    }

    /**
     * Execute a runtime special form and return what it produces for the caller to evaluate, or
     * null when [atom] is not one at its exact arity. A `match`/`if`/`==`/`empty`/`let` that is
     * built as data — by a rule body, a template, a quoted term — has no compiled node, so it is
     * interpreted here against the live space.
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
            // (if <cond> <then> <else>) — lazy: evaluate the condition, answer the ONE branch it
            // picks, or a recursive definition written as a term would never terminate.
            SPECIAL_IF -> if (atoms.size == 4) {
                evalTerm(spaceName, atoms[1], depth + 1).map { cond ->
                    if (JettaProgram.isTruthy(cond.bare())) atoms[2] else atoms[3]
                }
            } else null
            // (== a b) — structural equality of the evaluated operands; yields True/False.
            SPECIAL_EQ -> if (atoms.size == 3) {
                val a = evalTerm(spaceName, atoms[1], depth + 1).firstOrNull() ?: atoms[1]
                val b = evalTerm(spaceName, atoms[2], depth + 1).firstOrNull() ?: atoms[2]
                listOf(if (a == b) TRUE_SYMBOL else FALSE_SYMBOL)
            } else null
            // (let <pattern> <value> <body>) — a `let` built at run time (a source `let` is lowered
            // by `LetRewriter`), e.g. the reference's `(= ((lambda $var $body) $arg) (let $var $arg
            // $body))`. Evaluate the value, unify the pattern against each result, and answer the
            // substituted body. A value that does not unify contributes nothing, as in `letMatch`.
            SPECIAL_LET -> if (atoms.size == 4) {
                evalTerm(spaceName, atoms[2], depth + 1).mapNotNull { value ->
                    val s = HashMap<String, Atom>()
                    if (TypeEngine.unify(atoms[1], value.bare(), s)) TypeEngine.resolve(atoms[3], s) else null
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
        if (depth >= MAX_DEPTH) return listOf(atom)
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

    /**
     * The bag of a call whose head has no compiled definition, only rules that reach the space at
     * run time (see `Evaluation.__reduce`): [evaluateCall] on the call with its variables'
     * bindings substituted. The rules are asked by unification, so a free variable in the call is
     * bound per rule and each answer keeps its branch's bindings — `(get-state (status (Goal $goal)))`
     * over two `status` rules binds `$goal` once per goal.
     */
    fun reduceRuntimeRuleCall(spaceName: String, atom: Atom): List<Atom> {
        if (ResidualStats.enabled) ResidualStats.hit("__reduce", atom)
        val call = Matcher.resolveDeep(atom.bare())
        if (call !is Expression || call.atoms.isEmpty()) return listOf(call)
        return evaluateCall(spaceName, call)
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
     * or null when it is not one. Preferred over the space's rules, which hold the same clauses as
     * terms. Unlike [reduceViaRegistry], a primitive result is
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

    /** The reference interpreter's "no result" symbol — see [evalCall]. */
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
