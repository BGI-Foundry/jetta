package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.rewrite.messages.ExpectVariableOrConstantButFoundMessage
import net.singularity.jetta.runtime.space.Space

class FunctionRewriter(
    val messageCollector: MessageCollector,
    private val space: Space,
    /**
     * Optional sink that captures every plain top-level expression added to [space] for
     * the source currently being rewritten. The shared compile-time space stays the
     * resolver's input (cross-module symbol lookup needs the merged view), but the
     * collector lets the surrounding compiler driver record each source's *own* atoms
     * for per-module serialization. Null in tests / REPL where the collector isn't wired.
     */
    private val ownAtomsCollector: MutableList<Expression>? = null,
    /**
     * Whether [name] names a reducible call — a system builtin (`add-atom`, `remove-atom`, …)
     * or an already-registered external/imported function — as opposed to a data constructor.
     * User `=`-functions are tracked locally in [patterns]. Decides, e.g., whether a `match`
     * template containing such a call is reduced per binding rather than quoted as data.
     *
     * Backed by `Context.resolve`: system and imported functions are registered before user
     * sources are rewritten. Defaults to `false` (tests/REPL), which quotes templates.
     */
    private val isReducibleName: (String) -> Boolean = { false },
    /**
     * The parameter indices at which a builtin or an already-linked function takes its argument
     * INERT (`JvmMethod.inertAtomParams`). A held meta parameter passed there is a TERM, not a
     * value, so [holdMetaParams] does not force it. Defaults to none.
     */
    private val inertParamsOf: (String) -> Set<Int> = { emptySet() },
) : Rewriter {
    private val typeInfo = mutableMapOf<String, Atom>()

    /**
     * Per function, the parameter indices its `(: f (-> …))` declaration writes literally as `Atom`
     * — hyperon's meta-type for "pass the term, do not reduce it". Read off the declaration because
     * `asType()` also erases unknown types (`Number`, a user type) to `Atom` in [typeInfo].
     * Travels to codegen via `FunctionDefinition.declaredAtomParams` → `JvmMethod.templateAtomParams`.
     */
    private val literalAtomParams = mutableMapOf<String, Set<Int>>()

    /** As [literalAtomParams], for the meta-type `Expression`. Read only by [holdMetaParams]. */
    private val literalExpressionParams = mutableMapOf<String, Set<Int>>()

    /** Functions whose declaration writes the RESULT type literally as `Atom` — see [holdMetaParams]. */
    private val literalAtomResults = mutableSetOf<String>()
    private val annotations = mutableMapOf<String, List<Atom>>()
    private val patterns = mutableMapOf<String, MutableList<Pattern>>()
    private val runs = mutableListOf<Atom>()

    // Ordered top-level semantics ("space-query watermark"). Facts are added in source order, so
    // [factCount] when a `!`-run is seen is the count of facts declared above it. [runWatermarks]
    // records that per run (parallel to [runs]); [mkMain] emits `set-watermark!` before each run
    // whose watermark is short of the total, so runtime space queries see only the visible prefix.
    // See `docs/specs/ordered_top_level_semantics_plan.md`.
    private var factCount = 0
    private val runWatermarks = mutableListOf<Int>()

    // `ordinal` = the rule's source position among facts (== runtime storeIndex), or -1 when no
    // `!`-run precedes it (so no reduction guard is emitted — the hot facts-then-runs shape). See
    // [mkFunctions] / MatchBranch.sourceOrdinal / `docs/specs/ordered_top_level_semantics_plan.md`.
    // `raw` = the body as written, before any rewrite — what an `Atom`-result function answers.
    private data class Pattern(val pattern: Expression, val value: Atom, val ordinal: Int = -1, val raw: Atom? = null)

    /**
     * Heads whose `=` rules an `add-atom` stores or a `remove-atom` drops — at top level or inside a
     * function — so what they answer is decided by the space at run time, not by compiled code.
     * A call to one is wrapped in `(__reduce …)` (see `JettaProgram.__reduce`), which asks the
     * space when the call runs. Heads defined by a builtin or a linked module are excluded.
     */
    private var dynamicHeads = emptySet<String>()

    /** Heads this file defines by a top-level `=` rule — see [collectDynamicHeads]. */
    private var declaredHeads = emptySet<String>()

    /** Depth of positions whose content is DATA — a rule's text, an inert argument, a pattern. */
    private var dataDepth = 0

    override fun rewrite(source: ParsedSource): ParsedSource {
        val heads = collectDynamicHeads(source.code)
        dynamicHeads = if (isReducibleName(Predefined.REDUCE)) heads else emptySet()
        source.code.forEach {
            when (it) {
                is Expression -> rewriteTopLevelExpression(it)
                is Run -> rewriteTopLevelRun(it)
                else -> TODO()
            }
        }
        val mainPart = if (runs.isNotEmpty()) mkMain() else listOf()
        return ParsedSource(source.filename, mkFunctions() + mainPart)
    }

    private fun collectDynamicHeads(code: List<Atom>): Set<String> {
        val declared = mutableSetOf<String>()
        val nested = mutableSetOf<String>()
        fun ruleHead(e: Expression): String? =
            if ((e.atoms.firstOrNull() as? Special)?.value == Predefined.PATTERN && e.atoms.size == 3)
                ((e.atoms[1] as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name
            else null
        // Only a rule an `add-atom` stores or a `remove-atom` drops: a `(= (h …) $x)` elsewhere is a
        // QUERY — the pattern of a `match` — and `h` may well have no rule at all.
        fun walk(a: Atom) {
            if (a !is Expression) return
            if ((a.atoms.firstOrNull() as? Symbol)?.name in SPACE_EDITS && a.atoms.size == 3) {
                (a.atoms[2] as? Expression)?.let { e -> ruleHead(e)?.let { nested += it } }
            }
            a.atoms.forEach { walk(it) }
        }
        code.forEach { form ->
            when (form) {
                is Expression -> {
                    val head = ruleHead(form)
                    if (head != null) { declared += head; walk(form.atoms[2]) } else walk(form)
                }
                is Run -> walk(form.expression)
                else -> {}
            }
        }
        declaredHeads = declared
        // A head this file also defines is included: `(= (color) red)` then
        // `!(add-atom &self (= (color) blue))` makes `(color)` answer both.
        return nested.filterTo(mutableSetOf()) { !isReducibleName(it) }
    }

    /** Argument positions of [expression] whose content is data, not a call — see [dynamicHeads]. */
    private fun dataSlotsOf(expression: Expression): Set<Int> {
        val head = expression.atoms[0]
        if ((head as? Special)?.value == Predefined.PATTERN) return expression.atoms.indices.toSet()
        val name = (head as? Symbol)?.name ?: return emptySet()
        return when (name) {
            "let" -> setOf(1)
            "unify" -> setOf(2)
            else -> inertParamsOf(name).mapTo(mutableSetOf()) { it + 1 }
        }
    }

    private fun hasConstantsInPattern(pattern: Expression): Boolean =
        pattern.atoms.drop(1).any { it !is Variable }

    /**
     * A non-linear pattern repeats a variable across argument positions, e.g.
     * `(= (eq $x $x) T)`. Such a clause only matches when those positions are equal,
     * so it must compile through the guarded [Match] path, not the unconditional direct call.
     */
    private fun hasRepeatedVariables(pattern: Expression): Boolean {
        val names = pattern.atoms.drop(1).filterIsInstance<Variable>().map { it.name }
        return names.size != names.toSet().size
    }

    private fun extractFormalParams(expression: Expression): List<Variable> {
        val list = expression.atoms.drop(1).mapNotNull {
            // FIXME: it might be a value
            if (it is Variable) {
                it
            } else {
                messageCollector.add(ExpectVariableOrConstantButFoundMessage(expression))
                null
            }
        }
        if (list.size != expression.atoms.size - 1) throw RewriteException(expression)
        return list
    }

    private fun mkFormalParams(pattern: Expression): List<Variable> {
        var count = 0
        return pattern.atoms.drop(1).map { Variable(mkParamName(count++)) }
    }

    private fun mkParamName(index: Int) = "var${index}"

    /**
     * Recursively collects variables from a nested pattern expression,
     * recording their extraction paths relative to the formal parameter.
     *
     * For `(And $a $b)` with paramIndex=0:
     *   $a -> DestructureBinding("a", 0, [1])
     *   $b -> DestructureBinding("b", 0, [2])
     *
     * For `(And (Pair $x $y) $b)` with paramIndex=0:
     *   $x -> DestructureBinding("x", 0, [1, 1])
     *   $y -> DestructureBinding("y", 0, [1, 2])
     *   $b -> DestructureBinding("b", 0, [2])
     */
    private fun collectNestedVariables(
        atom: Atom,
        paramIndex: Int,
        currentPath: IntArray,
        bindings: MutableList<DestructureBinding>,
        changeVariables: ChangeVariables
    ) {
        when (atom) {
            is Variable -> {
                bindings.add(DestructureBinding(atom.name, paramIndex, currentPath.copyOf()))
                val syntheticName = "destr_${paramIndex}_${currentPath.joinToString("_")}"
                changeVariables[atom.name] = syntheticName
            }
            is Expression -> {
                atom.atoms.forEachIndexed { index, child ->
                    collectNestedVariables(
                        child,
                        paramIndex,
                        currentPath + index,
                        bindings,
                        changeVariables
                    )
                }
            }
            else -> { /* Symbol, Grounded — nothing to collect */ }
        }
    }

    private fun isConstantExpression(atom: Atom): Boolean {
        when (atom) {
            is Variable -> return false
            is Expression -> {
                atom.atoms.forEach {
                    if (!isConstantExpression(it)) return false
                }
            }
            else -> return true
        }
        return true
    }

    class ChangeVariables {
        val changeVariables = mutableMapOf<String, String>()

        private fun rewriteExpression(expression: Expression): Atom =
            expression.copy(atoms = expression.atoms.map(::rewriteAtom))

        private fun rewriteLambda(lambda: Lambda): Atom =
            lambda.copy(body = rewriteAtom(lambda.body))

        fun rewriteAtom(atom: Atom): Atom =
            when (atom) {
                is Variable -> {
                    val newName = changeVariables[atom.name]
                    if (newName != null) Variable(newName) else atom
                }
                is Expression -> rewriteExpression(atom)
                is Lambda -> rewriteLambda(atom)
                else -> atom
            }

        operator fun set(name: String, newName: String) {
            changeVariables[name] = newName
        }

        fun contains(name: String): Boolean = changeVariables.containsKey(name)
    }

    private fun collectVariableNames(atom: Atom, acc: MutableSet<String>) {
        when (atom) {
            is Variable -> acc.add(atom.name)
            is Expression -> atom.atoms.forEach { collectVariableNames(it, acc) }
            else -> {}
        }
    }

    private fun substitute(
        pattern: Pattern,
        branchIndex: Int,
    ): Pair<Atom, List<DestructureBinding>> {
        val changeVariables = ChangeVariables()
        val destructuredBindings = mutableListOf<DestructureBinding>()

        if (isConstantExpression(pattern.value)) return pattern.value to emptyList()
        pattern.pattern.atoms.drop(1).forEachIndexed { index, atom ->
            when (atom) {
                is Variable -> {
                    changeVariables[atom.name] = mkParamName(index)
                }
                is Expression -> {
                    collectNestedVariables(atom, index, intArrayOf(), destructuredBindings, changeVariables)
                }
                else -> { /* constant — nothing to rename */ }
            }
        }
        // Alpha-rename body-only variables with a per-branch suffix. The Matcher keys bindings
        // by NAME, so a `$y` bound in one clause would otherwise leak into a sibling clause's
        // free `$y`. Pattern variables keep their names: they are the call interface, bindings
        // a caller passes in and reads back (`$x` in `(deduce (… $x))`).
        val bodyVars = mutableSetOf<String>()
        collectVariableNames(pattern.value, bodyVars)
        bodyVars.forEach { name ->
            if (!changeVariables.contains(name)) {
                changeVariables[name] = "${name}__c$branchIndex"
            }
        }
        return changeVariables.rewriteAtom(pattern.value) to destructuredBindings
    }

    private fun mkCond(params: List<Variable>, pattern: Expression): Expression? {
        val cond = mutableListOf<Expression>()
        if (pattern.atoms.size == 1) return null
        // Track the first param a pattern variable bound to, so a repeated variable
        // (`(eq $x $x)`) emits an equality guard between the two argument positions.
        val seenVars = mutableMapOf<String, Variable>()
        params.zip(pattern.atoms.drop(1)).forEach { (variable, atom) ->
            when (atom) {
                is Grounded<*>, is Symbol -> {
                    cond.add(Expression(Special(Predefined.COND_EQ), variable, atom, position = pattern.position))
                }
                is Expression -> {
                    cond.add(Expression(Special(Predefined.COND_EQ), variable, atom, position = pattern.position))
                }
                is Variable -> {
                    val first = seenVars[atom.name]
                    if (first != null) {
                        cond.add(Expression(Special(Predefined.COND_EQ), first, variable, position = pattern.position))
                    } else {
                        seenVars[atom.name] = variable
                    }
                }
                else -> { /* nothing to guard */ }
            }
        }
        if (cond.isEmpty()) return null
        var result: Expression = cond[0]
        cond.drop(1).forEach {
            result = Expression(Special(Predefined.AND), result, it)
        }
        return result
    }

    /**
     * The parameter positions of a `(-> T1 T2 … R)` declaration written literally as `Atom`. Only a
     * flat arrow is inspected: a nested `(-> …)` parameter is a function value, not a term to hold
     * unreduced. `%Undefined%` is deliberately NOT included — it is the gradual wildcard, and its
     * argument is an ordinary value.
     */
    private fun literalAtomIndices(declaration: Atom, metaType: String = "Atom"): Set<Int> {
        val types = arrowTypes(declaration) ?: return emptySet()
        // drop the arrow itself and the result type
        val params = types.drop(1).dropLast(1)
        // The surface spelling, as `asType()` matches it below — `GroundedType`'s own name is private.
        return params.indices.filter { (params[it] as? Symbol)?.name == metaType }.toSet()
    }

    /** Whether a `(-> …)` declaration writes its result type literally as `Atom`. */
    private fun declaresAtomResult(declaration: Atom): Boolean =
        (arrowTypes(declaration)?.takeIf { it.size >= 2 }?.last() as? Symbol)?.name == "Atom"

    private fun arrowTypes(declaration: Atom): List<Atom>? {
        val types = (declaration as? Expression)?.atoms ?: return null
        if ((types.firstOrNull() as? Symbol)?.name != Predefined.ARROW &&
            (types.firstOrNull() as? Special)?.value != Predefined.ARROW
        ) return null
        return types
    }

    /**
     * Pass a meta-typed argument as the TERM and evaluate it where the body needs its value.
     *
     * The reference substitutes an argument whose parameter is declared `Expression` or `Atom`
     * unevaluated into the body, so it is reduced in a value position and left alone in a term
     * position: an inert parameter of the callee, a `quote`, or the result of an `Atom`-result
     * function (`(: q (-> Atom Atom)) (= (q $x) $x) !(q (+ 1 2))` answers `(+ 1 2)`). Here each
     * VALUE occurrence of a held parameter becomes `(__force $x)` (see `JettaProgram.__force`),
     * other occurrences stay, and `Context` makes the parameter inert so the call site passes the term.
     *
     * Which parameters are held, per function:
     *  * `Expression` — always, unless a clause destructures it: evaluating it at the call site
     *    would put a number where the descriptor wants an `Expression`.
     *  * `Atom` — only when some occurrence is a term position; otherwise the eager path is kept.
     *
     * A parameter some clause destructures or repeats is matched structurally instead. One that
     * reaches a pattern-binding form (`match`, `unify`, …) is left alone: a `(__force …)` inside a
     * pattern would be a different pattern.
     */
    private fun holdMetaParams(): Map<String, Set<Int>> {
        // Without the runtime's `__force` registered (a bare resolver in a test) nothing can
        // evaluate a held term, so nothing is held.
        if (!isReducibleName(Predefined.FORCE)) return emptyMap()
        // A held parameter of a function in THIS file is a term position for its callers, and
        // that can make one of THEIR `Atom` parameters held in turn — so decide to a fixpoint. The
        // sets only grow, and each is bounded by its declaration.
        var held = mapOf<String, Set<Int>>()
        repeat(MAX_HOLD_ROUNDS) {
            val next = patterns.keys.associateWith { heldParamsOf(it, held) }.filterValues { it.isNotEmpty() }
            if (next == held) return@repeat
            held = next
        }
        for ((name, chosen) in held) {
            val atomResult = name in literalAtomResults
            patterns[name] = patterns.getValue(name).mapTo(mutableListOf()) { clause ->
                val forced = chosen.mapTo(mutableSetOf()) { (clause.pattern.atoms[it + 1] as Variable).name }
                val value = walkMetaUses(clause.value, true, atomResult, held) { v, isTerm ->
                    if (!isTerm && v.name in forced) Expression(Symbol(Predefined.FORCE), v) else v
                }
                // A forced value is a bag, so a `superpose` tuple holding one becomes a union.
                clause.copy(value = unionSuperposeDeep(value))
            }
        }
        return held
    }

    /**
     * A function declaring its result literally `Atom` answers its body substituted, not reduced:
     * `(: q3 (-> Atom Atom)) (= (q3 $x) (foo (+ 1 1) $x))` gives `(foo (+ 1 1) (+ 1 2))` for
     * `(q3 (+ 1 2))` at the reference. So the body becomes the quoted term as written; parameters
     * in it are still evaluated or held by their own declared types.
     *
     * Excluded, and still reduced: a minimal-MeTTa body (`function`/`chain`/`eval`/`return`/`metta`
     * — the reference steps those afterwards, and full evaluation stands in for the stepping), a
     * multivalued function (annotated or overlapping clauses), and one with a function-typed
     * parameter, whose compiled-lambda value is not storable as data.
     */
    private fun templateAtomResultBodies() {
        for (name in literalAtomResults) {
            val clauses = patterns[name] ?: continue
            if (clauses.any { c -> c.raw == null || mentionsAny(c.raw, MINIMAL_METTA_STEPS) }) continue
            if (annotations[name].orEmpty().contains(PredefinedAtoms.MULTIVALUED)) continue
            if (!clausesAreMutuallyExclusive(clauses)) continue
            if ((typeInfo[name] as? ArrowType)?.types?.dropLast(1)?.any { it is ArrowType } == true) continue
            patterns[name] = clauses.mapTo(mutableListOf()) { c ->
                if (c.raw is Expression) c.copy(value = quoteAtom(c.raw)) else c
            }
        }
    }

    private fun mentionsAny(atom: Atom, names: Set<String>): Boolean = when (atom) {
        is Symbol -> atom.name in names
        is Expression -> atom.atoms.any { mentionsAny(it, names) }
        else -> false
    }

    /** One round of [holdMetaParams] for [name], given what is [held] so far. */
    private fun heldParamsOf(name: String, held: Map<String, Set<Int>>): Set<Int> {
        val clauses = patterns.getValue(name)
        val expressionParams = literalExpressionParams[name].orEmpty()
        val candidates = literalAtomParams[name].orEmpty() + expressionParams
        if (candidates.isEmpty()) return emptySet()
        val atomResult = name in literalAtomResults
        val usable = candidates.filter { i ->
            clauses.all { clause ->
                val v = clause.pattern.atoms.getOrNull(i + 1) as? Variable
                v != null && clause.pattern.atoms.count { it == v } == 1
            }
        }
        if (usable.isEmpty()) return emptySet()
        val uses = MetaUses()
        clauses.forEach { clause ->
            val names = usable.associateBy { (clause.pattern.atoms[it + 1] as Variable).name }
            walkMetaUses(clause.value, true, atomResult, held, { uses.opaqueNames += it }) { v, isTerm ->
                if (isTerm) names[v.name]?.let { uses.term += it }
                v
            }
            names.forEach { (n, i) -> if (n in uses.opaqueNames) uses.opaque += i }
            uses.opaqueNames.clear()
        }
        return usable.filterTo(mutableSetOf()) { i ->
            i !in uses.opaque && (i in expressionParams || i in uses.term)
        }
    }

    private class MetaUses {
        val term = mutableSetOf<Int>()
        val opaque = mutableSetOf<Int>()
        val opaqueNames = mutableSetOf<String>()
    }

    /**
     * Visit every variable occurrence of [atom], telling [onUse] whether it sits in a TERM position
     * (`true`) or a VALUE position, and rebuild the atom from what [onUse] returns — a parameter
     * [held] by a function of this file is a term position, like a builtin's inert one. [resultPos]:
     * the occurrence is (part of) what the function returns; with [atomResult] such an occurrence
     * is a term. A form that binds pattern variables is not descended — its variables are reported
     * through [onOpaque], so the parameter can be left on the existing path.
     */
    private fun walkMetaUses(
        atom: Atom,
        resultPos: Boolean,
        atomResult: Boolean,
        held: Map<String, Set<Int>>,
        onOpaque: (String) -> Unit = {},
        onUse: (Variable, Boolean) -> Atom,
    ): Atom {
        fun walk(a: Atom, res: Boolean): Atom = walkMetaUses(a, res, atomResult, held, onOpaque, onUse)
        fun asTerm(a: Atom): Atom { varNamesIn(a).forEach { onOpaque(it) }; return a }
        return when (atom) {
            is Variable -> onUse(atom, resultPos && atomResult)
            is Expression -> {
                val atoms = atom.atoms
                val head = atoms.firstOrNull() ?: return atom
                val headName = (head as? Symbol)?.name ?: (head as? Special)?.value
                when {
                    headName == Predefined.QUOTE -> {
                        atoms.drop(1).forEach { sub -> termUses(sub, onUse) }
                        atom
                    }
                    headName == Predefined.IF && atoms.size == 4 ->
                        atom.copy(listOf(head, walk(atoms[1], false), walk(atoms[2], resultPos), walk(atoms[3], resultPos)))
                    headName == "let" && atoms.size == 4 && atoms[1] is Variable ->
                        atom.copy(listOf(head, atoms[1], walk(atoms[2], false), walk(atoms[3], resultPos)))
                    head is Variable -> atom.copy(listOf(head) + atoms.drop(1).map { walk(it, false) })
                    headName != null && (headName in PATTERN_BINDING_HEADS || headName.startsWith("match")) ->
                        asTerm(atom)
                    headName != null && head is Symbol && !(headName in patterns || isReducibleName(headName)) ->
                        // a data constructor: evaluated where it stands, element by element
                        atom.copy(atoms.map { walk(it, resultPos) })
                    head is Symbol || head is Special -> {
                        val inert = when {
                            head !is Symbol -> emptySet()
                            headName in patterns -> held[headName].orEmpty()
                            else -> inertParamsOf(headName!!)
                        }
                        atom.copy(listOf(head) + atoms.drop(1).mapIndexed { i, arg ->
                            if (i in inert) { termUses(arg, onUse); arg } else walk(arg, false)
                        })
                    }
                    // a tuple headed by a number, a string, a nested expression: data
                    else -> atom.copy(atoms.map { walk(it, resultPos) })
                }
            }
            else -> atom
        }
    }

    private fun termUses(atom: Atom, onUse: (Variable, Boolean) -> Atom) {
        when (atom) {
            is Variable -> onUse(atom, true)
            is Expression -> atom.atoms.forEach { termUses(it, onUse) }
            else -> {}
        }
    }

    private fun mkFunctions(): List<Atom> {
        // A head whose rules change at run time is not compiled: its rules stay facts and every
        // call to it is a `__reduce` — see [dynamicHeads].
        dynamicHeads.forEach { patterns.remove(it) }
        templateAtomResultBodies()
        val held = holdMetaParams()
        val relationalCallees = computeRelationalCallees()
        return patterns.map { (name, list) ->
            if (list.size == 1 && !hasConstantsInPattern(list[0].pattern) &&
                !hasRepeatedVariables(list[0].pattern)
            ) {
                val pattern = list[0]
                FunctionDefinition(
                    name,
                    extractFormalParams(pattern.pattern),
                    typeInfo[name] as? ArrowType,
                    pattern.value,
                    annotations[name]?.toMutableList() ?: mutableListOf(),
                    position = pattern.pattern.position,
                    declaredAtomParams = literalAtomParams[name].orEmpty(),
                    heldAtomParams = held[name].orEmpty(),
                )
            } else {
                val arrowType = typeInfo[name] as? ArrowType
                val params = mkFormalParams(list[0].pattern)
                // A multi-clause (or constant-guarded) function compiles to a Match. It is
                // structurally multivalued only when two clause heads can match the same input;
                // multivaluedness from the bodies is found later by
                // MarkMultivaluedFunctionsRewriter. An exclusive Match compiles to scalar
                // dispatch (FunctionEmitter.emitScalarMatch).
                //
                // A non-grounded-value function called RELATIONALLY — some call site passes a
                // free variable, e.g. `(prevents (making $y) …)` — also stays multivalued: only
                // the multivalued Match reaches the space-unification path
                // (JettaCallSite.reduceOrInert) that can bind it. See computeRelationalCallees.
                if (!clausesAreMutuallyExclusive(list) ||
                    (!returnsGroundedValue(arrowType) && name in relationalCallees)
                ) {
                    enforceMultivaluedAnn(name)
                }
                FunctionDefinition(
                    name,
                    params,
                    arrowType,
                    Match(list.mapIndexed { branchIndex, it ->
                        val (body, bindings) = substitute(it, branchIndex)
                        MatchBranch(
                            mkCond(params, it.pattern),
                            body,
                            bindings,
                            it.ordinal
                        )
                    }, returnType = arrowType?.types?.last()),
                    annotations[name]?.toMutableList() ?: mutableListOf(),
                    position = list[0].pattern.position,
                    declaredAtomParams = literalAtomParams[name].orEmpty(),
                    heldAtomParams = held[name].orEmpty(),
                )
            }
        }
    }

    /**
     * Whole-program set of function names ever called RELATIONALLY — some call site passes an
     * argument carrying a free (unbound) variable. Such a call needs the space-unification
     * fallback (`JettaCallSite.reduceOrInert`), which only the multivalued Match emits, so a
     * relational callee must not become scalar dispatch.
     *
     * Over-approximates toward relational, the safe direction: the bound set at a call site is
     * just the enclosing clause's pattern variables (plus `let` bindings; runs bind nothing), and
     * any free variable anywhere inside an argument counts.
     */
    private fun computeRelationalCallees(): Set<String> {
        val relational = mutableSetOf<String>()

        fun walk(atom: Atom, bound: Set<String>) {
            if (atom !is Expression) return
            val head = atom.atoms.firstOrNull()
            // `let`/`let*` variables are bound in the body, so `(render $e)` in
            // `(let $e (gen $d) … (render $e) …)` is not relational. Runs before LetRewriter,
            // so `let`/`let*` are still literal here.
            if (head is Symbol && head.name == "let" && atom.atoms.size == 4) {
                walk(atom.atoms[2], bound)
                walk(atom.atoms[3], bound + collectVariableNames(atom.atoms[1]))
                return
            }
            if (head is Symbol && head.name == "let*" && atom.atoms.size == 3) {
                var b = bound
                (atom.atoms[1] as? Expression)?.atoms?.forEach { pair ->
                    if (pair is Expression && pair.atoms.size == 2) {
                        walk(pair.atoms[1], b)
                        b = b + collectVariableNames(pair.atoms[0])
                    }
                }
                walk(atom.atoms[2], b)
                return
            }
            (head as? Symbol)?.let { h ->
                val argsHaveFreeVar = atom.atoms.drop(1).any { arg ->
                    collectVariableNames(arg).any { it !in bound }
                }
                if (argsHaveFreeVar) relational.add(h.name)
            }
            atom.atoms.forEach { walk(it, bound) }
        }

        // Interprocedural fixpoint: once F is relational, all of F's parameters may be free, so
        // F's body is walked with nothing bound — `(green $x)` → frog → `(croaks $x)` makes
        // each callee relational in turn. Monotone, so it terminates.
        do {
            val before = relational.size
            patterns.forEach { (name, list) ->
                list.forEach { p ->
                    val bound =
                        if (name in relational) emptySet() else collectVariableNames(p.pattern)
                    walk(p.value, bound)
                }
            }
            runs.forEach { walk(it, emptySet()) }
        } while (relational.size > before)
        return relational
    }

    private fun enforceMultivaluedAnn(name: String) {
        val list = annotations.getOrPut(name) { listOf() }.toMutableList()
        list.add(PredefinedAtoms.MULTIVALUED)
        annotations[name] = list
    }

    /**
     * True when the function's declared return type is a grounded VALUE (Int/Double/Bool/
     * Long/String). Untyped or symbolic returns keep the multivalued default. The value-type
     * set is inlined to avoid a backend dependency.
     */
    private fun returnsGroundedValue(arrowType: ArrowType?): Boolean =
        when (arrowType?.types?.lastOrNull()) {
            GroundedType.INT, GroundedType.DOUBLE, GroundedType.BOOLEAN,
            GroundedType.LONG, GroundedType.STRING -> true
            else -> false
        }

    /**
     * True when the clause heads are provably pairwise disjoint — no input can match
     * two of them, so the merged Match yields at most one result. Sound but conservative:
     * it only reports exclusivity on a *concrete* discriminant difference (distinct head
     * symbol / literal / constructor tag at some argument position); anything it cannot
     * prove disjoint (a variable/wildcard position, same-constructor patterns differing
     * only deeper) is treated as possibly-overlapping, keeping the safe multivalued
     * default. Single-clause functions are trivially exclusive.
     */
    private fun clausesAreMutuallyExclusive(list: List<Pattern>): Boolean {
        if (list.size <= 1) return true
        for (i in list.indices) {
            for (j in i + 1 until list.size) {
                if (!clausesDisjoint(list[i].pattern, list[j].pattern)) return false
            }
        }
        return true
    }

    private fun clausesDisjoint(a: Expression, b: Expression): Boolean {
        val aArgs = a.atoms.drop(1)
        val bArgs = b.atoms.drop(1)
        if (aArgs.size != bArgs.size) return true // different arity → cannot both match
        // Disjoint iff some argument position carries two concrete, differing
        // discriminants. A wildcard (variable) position never establishes disjointness.
        return aArgs.indices.any { k ->
            val da = discriminant(aArgs[k])
            val db = discriminant(bArgs[k])
            da != null && db != null && da != db
        }
    }

    /**
     * The concrete shape a pattern position matches on, or null for a wildcard (a
     * variable, which matches anything). Two positions with differing non-null
     * discriminants can never both match the same value; data-class equality gives a
     * sound, collision-free comparison.
     */
    private sealed interface Discriminant {
        data class Sym(val name: String) : Discriminant
        data class Lit(val value: Any?) : Discriminant
        data class Ctor(val head: String, val arity: Int) : Discriminant
    }

    private fun discriminant(atom: Atom): Discriminant? = when (atom) {
        is Variable -> null
        is Symbol -> Discriminant.Sym(atom.name)
        is Grounded<*> -> Discriminant.Lit(atom.value)
        is Expression -> (atom.atoms.firstOrNull() as? Symbol)?.let { Discriminant.Ctor(it.name, atom.atoms.size) }
        else -> null
    }

    private fun mkMain(): List<Atom> {
        val result = mutableListOf<Atom>()
        // Emit a `set-watermark!` step only where the cutoff changes from the previous run
        // (`-1` = no filtering, also the initial state), so the common facts-then-runs shape
        // emits nothing. See `docs/specs/ordered_top_level_semantics_plan.md`.
        val total = factCount
        val mainBody = mutableListOf<Atom>()
        var lastEmitted = -1
        runs.forEachIndexed { i, run ->
            val wm = runWatermarks[i]
            val effWm = if (wm >= total) -1 else wm
            if (effWm != lastEmitted) {
                mainBody.add(Expression(listOf(Symbol(SET_WATERMARK), Grounded(effWm))))
                lastEmitted = effWm
            }
            mainBody.add(run)
        }
        result.add(
            FunctionDefinition(
                MAIN,
                listOf(),
                null,
                Expression(listOf(Special(Predefined.RUN_SEQ)) + mainBody),
                position = runs.first().position
            )
        )
        return result
    }

    private fun rewriteAtom(atom: Atom): Atom =
        when (atom) {
            is Expression -> rewriteExpression(atom)
            is Symbol -> {
                when (atom.name) {
                    Predefined.TRUE -> Grounded(true)
                    Predefined.FALSE -> Grounded(false)
                    else -> atom
                }
            }
            else -> atom
        }

    private fun mkArrow(expression: Expression): Atom {
        val components = expression.atoms.drop(1).map {
            when {
                // A nested arrow is a function type and folds into an inner `ArrowType`. Any other
                // parenthesised type — `($F $a)`, `(Pair $a $b)` — is a type application, left for
                // `asType` to erase to `Atom`; it must not be read as a function type.
                it is Expression && it.isArrow() -> mkArrow(it)
                else -> it
            }
        }
        // `(->)` — an arrow with no components — is hyperon's unit type, e.g.
        // `(: add-atoms (-> SpaceType Expression (->)))`; not a function type. It maps to ATOM
        // rather than UNIT, like `println!`: the unit value is the expression `()`, and a void
        // return cannot be bound by a `let`.
        if (components.isEmpty()) return GroundedType.ATOM
        return ArrowType(components)
    }

    /** Whether this type-position expression is a function type `(-> …)` rather than a type
     *  application like `($F $a)`. */
    private fun Expression.isArrow(): Boolean =
        atoms.firstOrNull().let { it is Special && it.value == Predefined.ARROW }

    /** hyperon's minimal-MeTTa sequencing primitive; rewritten onto `let`. */
    private val CHAIN_KEYWORD = "chain"

    /**
     * minimal MeTTa's explicit evaluation bracket. `(function X)` reduces X one step at a time
     * until it becomes `(return $v)`, and yields that `$v`. Both halves are rewritten away
     * (to identity).
     */
    private val FUNCTION_KEYWORD = "function"
    private val RETURN_KEYWORD = "return"

    /**
     * minimal MeTTa's unification branch, lowered onto the `unifyMatch` runtime helper by
     * [lowerUnify] — the one primitive here that is NOT rewritten away, because a failed match
     * has to reach an else-branch.
     */
    private val UNIFY_KEYWORD = "unify"
    private val CASE_KEYWORD = "case"
    private val MATCH_KEYWORD = "match"
    private val LET_VALUE_VARIABLE = "__letValue"
    private val CASE_VARIABLE = "__case"
    private val CASE_BAG_VARIABLE = "__caseBag"
    private val UNIFY_MATCH_KEYWORD = "unifyMatch"

    /**
     * minimal MeTTa's structural-comparison branch. Same lowering as [UNIFY_KEYWORD] minus the
     * bindings — nothing is bound by an equality — so both branches take no parameters.
     */
    private val IF_EQUAL_KEYWORD = "if-equal"
    private val IF_EQUAL_MATCH_KEYWORD = "ifEqual"

    /** The JIT-eval primitive, used to run an atom a program built at run time. */
    private val EVAL_KEYWORD = "eval"

    // Head symbols that arrive as ordinary IDENTs (not dedicated operator tokens like
    // `+`/`*`) and must be promoted to their Special form. Aliases map an alternate
    // surface spelling to a canonical Predefined name — hyperon writes modulo as `%`,
    // which the lexer sees as an IDENT rather than a token.
    private val specialAliases = mapOf(
        "%" to Predefined.MOD
    )

    private val specials = listOf(
        // A user-written `quote` must become the Special form every pass keys off; as a Symbol
        // head it would be a data constructor, whose arguments are evaluated.
        Predefined.QUOTE,
        Predefined.DIV,
        Predefined.MOD,
        Predefined.NOT,
        Predefined.AND,
        Predefined.OR,
        Predefined.XOR
    ) + specialAliases.keys

    private fun quoteAtom(atom: Atom): Atom =
        Expression(PredefinedAtoms.QUOTE, atom)

    /**
     * Check if an atom is a call to a known defined function (top-level).
     */
    private fun isFunctionCall(atom: Atom): Boolean {
        if (atom !is Expression) return false
        // The empty expression `()` is ordinary data — MeTTa's nil-like value, and a routine
        // operand (`(== $list ())`). It has no head to look up.
        val head = atom.atoms.firstOrNull() ?: return false
        return head is Symbol && patterns.containsKey(head.name)
    }

    private fun rewriteMatchCall(expression: Expression): Expression {
        val template = expression.atoms[3]

        if (isFunctionCall(template)) {
            val templateExpr = template as Expression
            val funcSymbol = templateExpr.atoms[0]
            val funcArgs = templateExpr.atoms.drop(1)

            if (funcArgs.size == 1 && funcArgs[0] is Variable) {
                val lambdaVar = Variable("__matchEvalArg")
                val matchCall = Expression(
                    expression.atoms[0],
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(funcArgs[0])
                )
                val lambdaBody = Expression(funcSymbol, lambdaVar)
                val lambda = Lambda(
                    listOf(lambdaVar),
                    null,
                    lambdaBody,
                    position = expression.position
                )
                return Expression(Special(Predefined.FLAT_MAP_), lambda, matchCall)
            }
        }

        // Chained `match` — the template is itself a `match`, evaluated per outer result:
        //
        //   (match &self (:= (S K K x) $r)
        //     (match &self (:= $r $r2) $r2))
        //
        // Rewritten as a flat-map: the outer match yields each binding of the shared variable
        // (`$r`), which becomes the lambda parameter of the recursively-rewritten inner match.
        // Only exactly one shared variable is handled.
        if (isMatchCall(template)) {
            val innerMatch = template as Expression
            val outerPattern = expression.atoms[2]
            val shared = collectVariableNames(outerPattern)
                .intersect(collectVariableNames(innerMatch))

            if (shared.size == 1) {
                val sharedVar = Variable(shared.first())
                val outerCall = Expression(
                    expression.atoms[0],         // match
                    expression.atoms[1],         // &self
                    quoteAtom(outerPattern),
                    quoteAtom(sharedVar)         // dst yields the shared var's binding per match
                )
                // Recurse so chained-of-chained matches collapse correctly.
                val innerRewritten = rewriteMatchCall(innerMatch)
                val lambda = Lambda(
                    listOf(sharedVar),
                    null,
                    innerRewritten,
                    position = expression.position
                )
                return Expression(Special(Predefined.FLAT_MAP_), lambda, outerCall)
            }
        }

        // A template with one nested call inside a data tuple:
        //   (match &self (Implication $a (Evaluation ($P $x))) (($P $x) proven by (explain $a)))
        // The call is lifted:
        //   flat-map? (\ $a. map? (\ $r. (($P $x) proven by $r))  (explain $a))
        //             (match &self <pattern> (quote $a))
        // so the outer match drives `$a` and each result `$r` is spliced back into the tuple.
        // Only one nested call, depending on exactly one match-bound variable.
        if (template is Expression) {
            val nestedCalls = collectNestedFunctionCalls(template)
            if (nestedCalls.size == 1) {
                val call = nestedCalls[0]
                val callName = (call.atoms[0] as? Symbol)?.name
                val matchVars = collectVariableNames(expression.atoms[2])
                val callVars = collectVariableNames(call).intersect(matchVars)
                // Only a multivalued call is lifted: map?/flat-map? need it to return a List.
                if (callName != null && callVars.size == 1 && isMultivaluedFunction(callName)) {
                    val driveVar = Variable(callVars.first())
                    val resultVar = Variable("__matchEvalRes")
                    val splicedTemplate = replaceSubExpression(template, call, resultVar)
                    val matchCall = Expression(
                        expression.atoms[0],
                        expression.atoms[1],
                        quoteAtom(expression.atoms[2]),
                        quoteAtom(driveVar)
                    )
                    val innerLambda = Lambda(
                        listOf(resultVar),
                        null,
                        splicedTemplate,
                        position = expression.position
                    )
                    val inner = Expression(Special(Predefined.MAP_), innerLambda, call)
                    val outerLambda = Lambda(
                        listOf(driveVar),
                        null,
                        inner,
                        position = expression.position
                    )
                    return Expression(Special(Predefined.FLAT_MAP_), outerLambda, matchCall)
                }
            }
        }

        // A template whose user-function calls are over the match's own pattern variables:
        //
        //   (match &self (.tv (Implication $y $x) (stv $s $c))
        //     (stv (* $s (s-tv (TV $y))) (* $c (c-tv (TV $y)))))
        //
        // The lambda path below cannot serve it: a pattern variable is captured into the lambda
        // when it is created, before the match has run. `matchReduceTemplate` substitutes first
        // and then reduces applicatively; data parts stay as written. Only user calls count
        // (`isFunctionCall` reads `patterns`); system-call templates keep the lambda path.
        if (template is Expression) {
            val nestedCalls = collectNestedFunctionCalls(template)
            val matchVars = collectVariableNames(expression.atoms[2])
            val dependsOnMatchVars = nestedCalls.any { call ->
                collectVariableNames(call).any { it in matchVars }
            }
            if (dependsOnMatchVars) {
                return expression.copy(
                    listOf(
                        Symbol("matchReduceTemplate"),
                        expression.atoms[1],
                        quoteAtom(expression.atoms[2]),
                        quoteAtom(template)
                    )
                )
            }
        }

        // General case: the template contains a reducible call (builtin, user or imported),
        // e.g. `((add-atom …) (remove-atom …))`. It is evaluated once per match binding: the
        // match's BoundAtom snapshot installs the pattern-variable bindings, and the template
        // reduces with its free variables resolved from them. The lambda parameter is a
        // throwaway: the pattern variables flow through the binding stack.
        if (templateHasReducibleCall(template)) {
            val throwaway = Variable("__matchTmpl")
            val matchCall = expression.copy(
                listOf(
                    expression.atoms[0],
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(throwaway)
                )
            )
            val lambda = Lambda(
                listOf(throwaway),
                null,
                rewriteAtom(template),
                position = expression.position
            )
            // map?, not flat-map?: the lambda yields ONE value per binding, not a List.
            return Expression(Special(Predefined.MAP_), lambda, matchCall)
        }

        // Grounded-operator template, e.g. `(match &kb (, …) (- $y $x))`: hyperon evaluates the
        // substituted `(- 1.5 0.7)` to 0.8. `matchReduce` runs each substituted result through
        // the runtime grounded-op reducer.
        if (templateIsGroundedOp(template)) {
            return expression.copy(
                listOf(
                    Symbol("matchReduce"),
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(template)
                )
            )
        }

        // A rule-body query — `(match &m (= (f 2) $x) $x)`, the template being the pattern's body
        // variable. hyperon evaluates the rule body it binds, so `matchReduceDeep` runs each
        // result through the full evaluator. Only this shape: a `match` over data facts keeps
        // returning its bindings verbatim.
        if (templateIsRuleBodyVariable(expression.atoms[2], template)) {
            return expression.copy(
                listOf(
                    Symbol("matchReduceDeep"),
                    expression.atoms[1],
                    quoteAtom(expression.atoms[2]),
                    quoteAtom(template)
                )
            )
        }

        return expression.copy(
            listOf(
                expression.atoms[0],
                expression.atoms[1],
                quoteAtom(expression.atoms[2]),
                quoteAtom(expression.atoms[3])
            )
        )
    }

    /** Grounded binary operators whose surface/Predefined spellings a match template may use. */
    private val groundedOpNames = setOf(
        "+", "-", "*", "/", "div", "%", "mod", "<", ">", "<=", ">=", "==",
    )

    /**
     * Is this a rule-BODY query — pattern `(= <lhs> $x)` whose template is that same `$x`? Then
     * the match answers with a rule body, which the enclosing form evaluates in hyperon. Both
     * spellings of the `=` head are accepted (a [Special] after canonicalisation, a [Symbol] as
     * written).
     */
    private fun templateIsRuleBodyVariable(pattern: Atom, template: Atom): Boolean {
        if (template !is Variable) return false
        if (pattern !is Expression || pattern.atoms.size != 3) return false
        val head = when (val h = pattern.atoms[0]) {
            is Special -> h.value
            is Symbol -> h.name
            else -> return false
        }
        if (head != Predefined.PATTERN) return false
        return (pattern.atoms[2] as? Variable)?.name == template.name
    }

    /**
     * Is [atom] a grounded-operator application `(op a b)` — head a Special (`+`/`-`/…) or a
     * grounded-op Symbol (`div`/`mod`)? Such a match template is evaluated after binding
     * substitution (routed to `matchReduce`). Special-headed arithmetic is invisible to
     * [templateHasReducibleCall], which only sees Symbol heads.
     */
    private fun templateIsGroundedOp(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.size != 3) return false
        val op = when (val h = atom.atoms[0]) {
            is Special -> h.value
            is Symbol -> h.name
            else -> return false
        }
        return op in groundedOpNames
    }

    /**
     * Does [atom] contain, anywhere, a reducible call — an Expression whose head Symbol is a
     * user function ([patterns]) or a system/imported function ([isReducibleName])? A nested
     * `match` is excluded (the chained-match path handles it); Special-headed forms
     * (arithmetic/if/…) are naturally excluded since their head is not a Symbol. Drives
     * [rewriteMatchCall]'s decision to reduce the template per binding rather than quote it.
     */
    private fun templateHasReducibleCall(atom: Atom): Boolean = when (atom) {
        is Expression -> {
            val headName = (atom.atoms.firstOrNull() as? Symbol)?.name
            val headIsReducible = headName != null && headName != "match" &&
                (patterns.containsKey(headName) || isReducibleName(headName))
            headIsReducible || atom.atoms.any { templateHasReducibleCall(it) }
        }

        else -> false
    }

    /**
     * Collect function-call sub-expressions (head is a Symbol naming a known defined
     * function) anywhere inside [atom]. Used by [rewriteMatchCall] to detect calls
     * nested inside a compound match template.
     */
    private fun collectNestedFunctionCalls(atom: Atom): List<Expression> {
        val result = mutableListOf<Expression>()
        fun walk(a: Atom) {
            if (a is Expression) {
                if (isFunctionCall(a)) result.add(a)
                a.atoms.forEach(::walk)
            }
        }
        walk(atom)
        return result
    }

    /**
     * Structurally replace every occurrence of [target] inside [atom] with [replacement].
     * Used by [rewriteMatchCall] to splice a nested call's fresh result variable back into
     * the surrounding template. ([Expression.equals] is structural.)
     */
    private fun replaceSubExpression(atom: Atom, target: Expression, replacement: Atom): Atom =
        when {
            atom == target -> replacement
            atom is Expression -> atom.copy(atom.atoms.map { replaceSubExpression(it, target, replacement) })
            else -> atom
        }

    /**
     * Whether [name] is a multivalued (List-returning) function, mirroring the
     * single-clause/linear test in [mkFunctions]: a function is single-valued only if it
     * has exactly one clause with no constants and no repeated variables in its pattern.
     */
    private fun isMultivaluedFunction(name: String): Boolean {
        val list = patterns[name] ?: return false
        return !(list.size == 1 &&
            !hasConstantsInPattern(list[0].pattern) &&
            !hasRepeatedVariables(list[0].pattern))
    }

    private fun isMatchCall(atom: Atom): Boolean {
        if (atom !is Expression) return false
        val head = atom.atoms.firstOrNull() ?: return false
        return head is Symbol && head.name == "match"
    }

    private fun collectVariableNames(atom: Atom): Set<String> {
        val result = mutableSetOf<String>()
        fun walk(a: Atom) {
            when (a) {
                is Variable -> result.add(a.name)
                is Expression -> a.atoms.forEach(::walk)
                else -> {}
            }
        }
        walk(atom)
        return result
    }

    /**
     * Fallback lowering of `(case S ((P1 B1) (P2 B2) …))` for forms [desugarCase] declines (a
     * malformed clause list). Desugars to a `let` binding the scrutinee over a right-nested `if`
     * chain:
     *   - a literal / symbol pattern Pi becomes `(if (== $case Pi) Bi rest)`;
     *   - a variable pattern binds and short-circuits — `(let Pi $case Bi)`;
     *   - an `Empty` pattern is skipped.
     * The final fallthrough is `()`. Structural patterns are compared with `==`, not unified.
     */
    private fun rewriteCaseCall(expression: Expression): Atom {
        val scrutinee = rewriteAtom(expression.atoms[1])
        val clausesExpr = expression.atoms[2] as? Expression ?: return expression
        val clauses = clausesExpr.atoms.filterIsInstance<Expression>().filter { it.atoms.size == 2 }
        val caseVar = Variable("__case")
        var acc: Atom = Expression(emptyList())
        for (clause in clauses.asReversed()) {
            val pat = clause.atoms[0]
            val body = rewriteAtom(clause.atoms[1])
            acc = when {
                pat is Variable ->
                    Expression(Symbol(LetRewriter.LET_KEYWORD), pat, caseVar, body)

                pat is Symbol && pat.name == "Empty" -> acc

                else -> Expression(
                    Special(Predefined.IF),
                    Expression(Special(Predefined.COND_EQ), caseVar, pat),
                    body,
                    acc
                )
            }
        }
        return Expression(Symbol(LetRewriter.LET_KEYWORD), caseVar, scrutinee, acc)
    }

    /**
     * Lower minimal MeTTa's `(unify $a $b $then $else)` onto the runtime `JettaProgram.unifyMatch`
     * helper — `(unifyMatch (names…) $a $b (\ (names…) $then) (\ () $else))`.
     *
     * The two atoms are unified symmetrically (the pattern may be on either side), and only the
     * taken branch is evaluated, hence two lambdas.
     *
     * The then-branch's parameters are exactly the variables the unification binds that are NOT
     * already in [scope]: an in-scope name must stay a capture of the enclosing slot, and as a
     * parameter it would be shadowed by an unbound `Variable`. Scope is threaded top-down because
     * a `unify`'s pattern variables are binders for its then-branch but ordinary values for a
     * `unify` nested in that branch.
     *
     * Divergence: the then-branch is a compiled lambda, evaluated with the bindings but not
     * substituted into. Visible only when the branch is a runtime-built template sharing variable
     * names with the unified pair.
     */
    private fun lowerUnify(expression: Expression, scope: Set<String>, alsoBound: List<String> = emptyList()): Atom {
        val a = expression.atoms[1]
        val b = expression.atoms[2]
        val thenBranch = expression.atoms[3]
        val elseBranch = expression.atoms[4]
        // [alsoBound]: variables the unification binds although neither side NAMES them here —
        // the free variables of a pattern-`let`'s value, which reaches `unify` as `$__letValue`.
        val bound = (varNamesIn(a) + varNamesIn(b) + alsoBound).distinct().filter { it !in scope }
        val inner = scope + bound
        val params = Expression(bound.map { Variable(it) }, position = expression.position)
        return Expression(
            listOf(
                Symbol(UNIFY_MATCH_KEYWORD, position = expression.position),
                // The parameter NAMES, as Symbols: the runtime helper needs them to pass the
                // bindings positionally, and a quoted Symbol never collapses to a slot the way a
                // quoted Variable would. See JettaProgram.unifyMatch.
                Expression(bound.map { Symbol(it) }, position = expression.position),
                lowerUnifyForms(a, scope),
                lowerUnifyForms(b, scope),
                Expression(
                    listOf(Special(Predefined.LAMBDA), params, lowerUnifyForms(thenBranch, inner)),
                    position = thenBranch.position,
                ),
                Expression(
                    listOf(
                        Special(Predefined.LAMBDA),
                        Expression(emptyList(), position = elseBranch.position),
                        lowerUnifyForms(elseBranch, scope),
                    ),
                    position = elseBranch.position,
                ),
            ),
            position = expression.position,
        )
    }

    /**
     * Lower `(if-equal $a $b $then $else)` onto the runtime `ifEqual` helper. [lowerUnify]'s
     * sibling: the same two-branch shape, but an equality binds nothing, so both branches are
     * parameterless and no scope analysis is needed — only the recursion into them.
     */
    private fun lowerIfEqual(expression: Expression, scope: Set<String>): Atom {
        fun branch(atom: Atom): Atom = Expression(
            listOf(
                Special(Predefined.LAMBDA),
                Expression(emptyList(), position = atom.position),
                lowerUnifyForms(atom, scope),
            ),
            position = atom.position,
        )
        return Expression(
            listOf(
                Symbol(IF_EQUAL_MATCH_KEYWORD, position = expression.position),
                lowerUnifyForms(expression.atoms[1], scope),
                lowerUnifyForms(expression.atoms[2], scope),
                branch(expression.atoms[3]),
                branch(expression.atoms[4]),
            ),
            position = expression.position,
        )
    }

    /**
     * `(case VAL ((PAT BODY) …))` as the reference defines it: every result of VAL is matched
     * against the patterns by UNIFICATION, the first clause that unifies wins, and a result no
     * clause unifies with yields nothing. An `Empty` clause fires when VAL has no result at all.
     *
     *     (let $__case VAL (unify $__case PAT1 BODY1 (unify $__case PAT2 BODY2 (empty))))
     *
     * and, with an `(Empty E)` clause, VAL's results are collected first so that their absence
     * can be seen:
     *
     *     (let $__bag (collapse VAL) (unify $__bag () E (let $__case (superpose $__bag) …)))
     *
     * Returns null for a malformed clause list.
     */
    private fun desugarCase(expression: Expression): Atom? {
        val clausesExpr = expression.atoms[2] as? Expression ?: return null
        val clauses = clausesExpr.atoms.map { it as? Expression ?: return null }
        if (clauses.any { it.atoms.size != 2 }) return null
        val position = expression.position
        fun sym(name: String) = Symbol(name, position = position)
        fun expr(vararg atoms: Atom) = Expression(atoms.toList(), position = position)
        val caseVar = Variable(CASE_VARIABLE, position = position)
        val isEmptyClause = { c: Expression -> (c.atoms[0] as? Symbol)?.name == "Empty" }
        var chain: Atom = expr(sym("empty"))
        for (clause in clauses.filterNot(isEmptyClause).asReversed()) {
            chain = expr(sym(UNIFY_KEYWORD), caseVar, clause.atoms[0], clause.atoms[1], chain)
        }
        val emptyClause = clauses.firstOrNull(isEmptyClause)
            ?: return expr(sym(LetRewriter.LET_KEYWORD), caseVar, expression.atoms[1], chain)
        val bag = Variable(CASE_BAG_VARIABLE, position = position)
        // The emptiness test is a `unify` against `()` rather than an `if`: its branches are
        // lambdas, so the `superpose` over the bag is lifted INSIDE the else-branch. Under an `if`
        // the lift hoists it above the test, and an empty bag then maps over nothing at all.
        return expr(
            sym(LetRewriter.LET_KEYWORD), bag, expr(sym("collapse"), expression.atoms[1]),
            expr(
                sym(UNIFY_KEYWORD), bag, Expression(emptyList(), position = position),
                emptyClause.atoms[1],
                expr(sym(LetRewriter.LET_KEYWORD), caseVar, expr(sym("superpose"), bag), chain),
            ),
        )
    }

    /**
     * A `match` whose template BRANCHES — holds an `if`, a `unify` or a `case` — evaluated the way
     * the reference evaluates it: once per match, with the pattern's variables bound to that
     * match's values.
     *
     *     (match S P T)  →  (let ($v1 … $vn) (match S P ($v1 … $vn)) T)
     *
     * The match answers the tuple of its variables' values, and the pattern-`let` makes those
     * variables parameters of the lambda holding T. The template paths of [rewriteMatchCall]
     * cannot serve a branching form: a template compiled as a lambda captures the pattern
     * variables before the match has run.
     *
     * Only variables not already in [scope] become parameters: one bound around the `match` is a
     * value the pattern is matched against, and stays a capture of the enclosing slot.
     */
    private fun evaluateTemplateOverBindings(expression: Expression, scope: Set<String>): Atom {
        val position = expression.position
        val names = varNamesIn(expression.atoms[2]).filter { it !in scope }
        fun tuple() = Expression(names.map { Variable(it, position = position) }, position = position)
        return Expression(
            listOf(
                Symbol(LetRewriter.LET_KEYWORD, position = position),
                tuple(),
                expression.copy(atoms = listOf(expression.atoms[0], expression.atoms[1], expression.atoms[2], tuple())),
                expression.atoms[3],
            ),
            position = position,
        )
    }

    /** Whether [atom] holds a form whose branch depends on a VALUE: `if`, `unify`, `case`. */
    private fun containsBranchingForm(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.isEmpty()) return false
        val head = atom.atoms[0]
        if (head == PredefinedAtoms.QUOTE || (head as? Symbol)?.name == Predefined.QUOTE) return false
        // The parser already makes `if` a `Special`; `unify`/`case` are still Symbols here.
        val name = (head as? Symbol)?.name ?: (head as? Special)?.value
        if ((name == Predefined.IF && atom.atoms.size == 4) ||
            (name == UNIFY_KEYWORD && atom.atoms.size == 5) ||
            (name == CASE_KEYWORD && atom.atoms.size == 3)
        ) return true
        return atom.atoms.any { containsBranchingForm(it) }
    }

    /**
     * A `let` left-hand side that is a STRUCTURE to unify, not a variable to bind: any expression
     * but the `(quote $v)` form, which `LetRewriter` lowers onto its quote peeler.
     */
    private fun isStructuralPattern(lhs: Atom): Boolean {
        if (lhs !is Expression) return false
        val head = lhs.atoms.firstOrNull()
        val isQuote = head == PredefinedAtoms.QUOTE || (head as? Symbol)?.name == Predefined.QUOTE ||
            (head as? Special)?.value == Predefined.QUOTE
        return !(isQuote && lhs.atoms.size == 2 && lhs.atoms[1] is Variable)
    }

    /** Variable names in [atom], in document order. */
    private fun varNamesIn(atom: Atom): List<String> {
        val out = mutableListOf<String>()
        fun go(a: Atom) {
            when (a) {
                is Variable -> out.add(a.name)
                is Expression -> a.atoms.forEach(::go)
                else -> {}
            }
        }
        go(atom)
        return out.distinct()
    }

    /**
     * Rewrite every `unify` form in [atom] with [scope] carrying the variable names bound around
     * it. Binder forms (`let`, `let*`, `chain`, a lambda, and `unify`'s own then-branch) extend
     * the scope for their body only; `quote`d data is left untouched.
     */
    private fun lowerUnifyForms(atom: Atom, scope: Set<String>): Atom {
        if (atom !is Expression || atom.atoms.isEmpty()) return atom
        val head = atom.atoms[0]
        val name = (head as? Symbol)?.name
        if (head == PredefinedAtoms.QUOTE || name == Predefined.QUOTE) return atom
        if (name == UNIFY_KEYWORD && atom.atoms.size == 5) return lowerUnify(atom, scope)
        if (name == CASE_KEYWORD && atom.atoms.size == 3) {
            desugarCase(atom)?.let { return lowerUnifyForms(it, scope) }
        }
        if (name == IF_EQUAL_KEYWORD && atom.atoms.size == 5) return lowerIfEqual(atom, scope)
        if (name == LetRewriter.LET_KEYWORD && atom.atoms.size == 4 && isStructuralPattern(atom.atoms[1])) {
            // A pattern-`let` is a `unify`, as the reference defines it:
            // `(= (let $p $a $t) (unify $a $p $t Empty))`. So it binds the variables of both
            // sides — `(let ($a $b 3) (1 2 $c) …)` gives `$c` = 3. A failed match yields nothing.
            // The value is evaluated first through a variable `let`, as the reference's `let`
            // reduces it before handing it to `unify`.
            val position = atom.position
            val value = Variable(LET_VALUE_VARIABLE, position = position)
            // A variable free in the value is bound by the unification to the pattern's subterm,
            // which may be a computation (`$z` bound to an `if`); the reference evaluates it after
            // substitution, so it is forced where its value is used.
            val valueFree = varNamesIn(atom.atoms[2]).distinct().filter { it !in scope && it != LET_VALUE_VARIABLE }
            val body = if (valueFree.isEmpty() || !isReducibleName(Predefined.FORCE)) atom.atoms[3]
            else walkMetaUses(atom.atoms[3], true, false, emptyMap()) { v, isTerm ->
                if (!isTerm && v.name in valueFree) Expression(Symbol(Predefined.FORCE), v) else v
            }
            val unify = Expression(
                listOf(
                    Symbol(UNIFY_KEYWORD, position = position), value, atom.atoms[1], body,
                    Expression(listOf(Symbol("empty", position = position)), position = position),
                ),
                position = position,
            )
            return Expression(
                listOf(
                    Symbol(LetRewriter.LET_KEYWORD, position = position), value,
                    lowerUnifyForms(atom.atoms[2], scope),
                    lowerUnify(unify, scope + LET_VALUE_VARIABLE, valueFree),
                ),
                position = position,
            )
        }
        if (name == LetRewriter.LET_KEYWORD && atom.atoms.size == 4) {
            return atom.copy(
                atoms = listOf(
                    head,
                    atom.atoms[1],
                    lowerUnifyForms(atom.atoms[2], scope),
                    lowerUnifyForms(atom.atoms[3], scope + varNamesIn(atom.atoms[1])),
                )
            )
        }
        // `(match SPACE PATTERN TEMPLATE)` binds PATTERN's variables in TEMPLATE: a `unify` (or a
        // `case`) in the template must see them as values, not as fresh binders of its own.
        if (name == MATCH_KEYWORD && atom.atoms.size == 4) {
            if (containsBranchingForm(atom.atoms[3])) {
                return lowerUnifyForms(evaluateTemplateOverBindings(atom, scope), scope)
            }
            return atom.copy(
                atoms = listOf(
                    head,
                    lowerUnifyForms(atom.atoms[1], scope),
                    atom.atoms[2],
                    lowerUnifyForms(atom.atoms[3], scope + varNamesIn(atom.atoms[2])),
                )
            )
        }
        // `(chain X $v T)` binds `$v` in T only. Handled here as written, before the rewrite onto
        // `let` further down, so a `unify` in either position sees the right scope.
        if (name == CHAIN_KEYWORD && atom.atoms.size == 4) {
            return atom.copy(
                atoms = listOf(
                    head,
                    lowerUnifyForms(atom.atoms[1], scope),
                    atom.atoms[2],
                    lowerUnifyForms(atom.atoms[3], scope + varNamesIn(atom.atoms[2])),
                )
            )
        }
        if (name == LetRewriter.LETSTAR_KEYWORD && atom.atoms.size == 3) {
            val bindings = atom.atoms[1] as? Expression ?: return atom
            // `let*` is nested `let`s, desugared here so each pair takes the `let` branch above
            // with the scope its predecessors built (a structural pair lowers through `unify`).
            if (bindings.atoms.any { it !is Expression || it.atoms.size != 2 }) return atom
            val nested = bindings.atoms.foldRight(atom.atoms[2]) { pair, body ->
                pair as Expression
                Expression(
                    listOf(Symbol(LetRewriter.LET_KEYWORD, position = atom.position), pair.atoms[0], pair.atoms[1], body),
                    position = atom.position,
                )
            }
            return lowerUnifyForms(nested, scope)
        }
        if (head is Special && head.value == Predefined.LAMBDA && atom.atoms.size == 3) {
            return atom.copy(
                atoms = listOf(
                    head,
                    atom.atoms[1],
                    lowerUnifyForms(atom.atoms[2], scope + varNamesIn(atom.atoms[1])),
                )
            )
        }
        return atom.copy(atoms = atom.atoms.map { lowerUnifyForms(it, scope) })
    }

    private fun rewriteAssertionCall(expression: Expression): Expression {
        if (expression.atoms.size != 3) return expression
        return expression.copy(
            atoms = listOf(
                expression.atoms[0],
                rewriteAtom(expression.atoms[1]),
                quoteAtom(expression.atoms[2])
            )
        )
    }

    private fun rewriteExpression(expression: Expression): Atom {
        if (expression.atoms.isEmpty()) return expression
        val func = expression.atoms[0]
        // Quoted data is never rewritten: it must reach a JIT `eval` exactly as written, which
        // re-runs this pipeline on it.
        if (func == PredefinedAtoms.QUOTE) return expression
        // A source `quote` holds its argument and keeps its wrapper (the reference's
        // `(: quote (-> Atom Atom))` + `(= (quote $atom) NotReducible)`): `(quote (+ 1 2))`
        // answers itself. So it becomes the internal quote of the whole term.
        if (func is Symbol && func.name == Predefined.QUOTE && expression.atoms.size == 2) {
            return Expression(PredefinedAtoms.QUOTE, expression, position = expression.position)
        }
        if (func is Symbol && func.name == "match") return rewriteMatchCall(expression)
        // `(chain X $v T)` binds $v to the value of X and yields T, so it is rewritten onto `let`.
        // Divergence: hyperon's `chain` takes ONE reduction step, `let` evaluates fully; the
        // answers differ only for a program relying on stepwise control.
        if (func is Symbol && func.name == CHAIN_KEYWORD && expression.atoms.size == 4) {
            // A bare variable in the stepped position means "run the program it holds" (the
            // reference `map-atom` does `(chain $map-expr $head-mapped …)`); a `let` would bind the
            // term unevaluated, so it goes through `eval`.
            val stepped = expression.atoms[1]
            val value = if (stepped is Variable)
                Expression(Symbol(EVAL_KEYWORD, position = stepped.position), stepped, position = stepped.position)
            else stepped
            val let = Expression(
                Symbol(LetRewriter.LET_KEYWORD, position = func.position),
                expression.atoms[2],
                value,
                expression.atoms[3],
                position = expression.position,
            )
            chainLets += let
            return rewriteAtom(let)
        }
        forceLetTemplate(expression)?.let { return rewriteAtom(it) }
        // `function`/`return` are minimal MeTTa's evaluation bracket, which marks when to stop
        // stepping. JeTTa does not step — it evaluates to a value — so both become the identity.
        // Same divergence as `chain`. A user function of either name is shadowed; hyperon
        // reserves both names too.
        if (func is Symbol && expression.atoms.size == 2 &&
            (func.name == FUNCTION_KEYWORD || func.name == RETURN_KEYWORD)
        ) {
            return rewriteAtom(expression.atoms[1])
        }
        if (func is Symbol && func.name == "case" && expression.atoms.size == 3) return rewriteCaseCall(expression)
        if (isReducibleName(Predefined.SUPERPOSE_VALUE)) unionSuperpose(expression)?.let { return rewriteAtom(it) }
        if (func is Symbol && func.name == "assertEqualToResult") return rewriteAssertionCall(expression)
        return rewriteExpressionArguments(expression).let {
            when {
                func is Special && func.value == Predefined.ARROW -> mkArrow(it)
                // 2-arg `(if cond then)` — hyperon sugar for "then when cond, else Empty".
                // Padded with an empty-tuple else so downstream `if` sites can assume 3 args.
                func is Special && func.value == Predefined.IF && it.atoms.size == 3 ->
                    it.copy(atoms = it.atoms + Expression(emptyList()))
                func is Symbol && specials.contains(func.name) && !isOutOfShapeAsSpecial(it) ->
                    mkSpecialFromSymbol(it)
                func is Symbol && dataDepth == 0 && func.name in dynamicHeads ->
                    Expression(Symbol(Predefined.REDUCE, position = func.position), it, position = it.position)
                else -> it
            }
        }
    }

    /**
     * `(superpose (e1 … en))` over a literal tuple holding a CALL is the UNION of what each element
     * evaluates to: the reference hands back the elements and evaluates each one, so
     * `(superpose ((wu1) (wu2)))` over an empty `(wu1)` answers `(wu2)`'s value alone. Compiled as
     * written, the tuple would be a data constructor whose multivalued elements are lifted into a
     * product. Rewritten to
     * `(__superpose (union-atom (collapse e1) (union-atom … (collapse en))))`: each `collapse`
     * takes its element's bag whole. A tuple of data only (`(a b c)`, `((a b) (c d))`) is left alone.
     */
    private fun unionSuperpose(expression: Expression): Expression? {
        val head = expression.atoms[0] as? Symbol ?: return null
        if (head.name != SUPERPOSE || expression.atoms.size != 2) return null
        val tuple = expression.atoms[1] as? Expression ?: return null
        // `(superpose (f …))` superposes what the CALL answers — a tuple only once it has run.
        if (tuple.atoms.isEmpty() || isCall(tuple) || !tuple.atoms.any { isCall(it) }) return null
        val pos = expression.position
        val parts = tuple.atoms.map { Expression(Symbol(COLLAPSE, position = pos), it, position = pos) }
        val union = parts.dropLast(1).foldRight(parts.last() as Atom) { part, acc ->
            Expression(Symbol(UNION_ATOM, position = pos), part, acc, position = pos)
        }
        // `__superpose`, not `superpose`: an Expression argument of `superpose` is the literal
        // tuple (the reference does not evaluate it), so `(superpose (union-atom …))` would
        // superpose `union-atom` and its operands.
        return Expression(Symbol(Predefined.SUPERPOSE_VALUE, position = head.position), union, position = pos)
    }

    private fun unionSuperposeDeep(atom: Atom): Atom {
        if (atom !is Expression || atom.atoms.isEmpty()) return atom
        if (atom.atoms[0] == PredefinedAtoms.QUOTE || (atom.atoms[0] as? Symbol)?.name == Predefined.QUOTE) return atom
        val inner = atom.copy(atoms = atom.atoms.map { unionSuperposeDeep(it) })
        return if (isReducibleName(Predefined.SUPERPOSE_VALUE)) unionSuperpose(inner) ?: inner else inner
    }

    /** A call to a function of this file, a builtin or a linked one — not a data tuple. */
    private fun isCall(atom: Atom): Boolean {
        val name = ((atom as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name ?: return false
        return name in declaredHeads || isReducibleName(name)
    }

    /** The `let`s made from a `chain`, or already forced, by identity — see [forceLetTemplate]. */
    private val chainLets = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Expression, Boolean>())

    /**
     * A `let` template is REDUCED after substitution: `(let $x (cons-atom + (1 2)) $x)` answers 3
     * and `(… (foo $x))` answers `(foo 3)` at the reference. A compiled template uses the
     * VALUE as it was bound, which is right whenever that value is already a normal form — what any
     * call answers — so only a value that can be an UNREDUCED term is forced where the template
     * uses it: a term built by a grounded operation ([TERM_BUILDERS]) or the result of a function
     * that declares its result `Atom`. Not a `let` made from a `chain`: minimal MeTTa's
     * `(function (chain (cons-atom + (1 2)) $x (return $x)))` answers the term `(+ 1 2)`.
     */
    private fun forceLetTemplate(expression: Expression): Expression? {
        if ((expression.atoms[0] as? Symbol)?.name != LetRewriter.LET_KEYWORD || expression.atoms.size != 4) return null
        if (expression in chainLets) return null
        val v = expression.atoms[1] as? Variable ?: return null
        val source = ((expression.atoms[2] as? Expression)?.atoms?.firstOrNull() as? Symbol)?.name ?: return null
        if (source !in TERM_BUILDERS && source !in literalAtomResults) return null
        if (!isReducibleName(Predefined.FORCE)) return null
        var forced = false
        // Where the template needs the VALUE: the template itself, a tuple's element, an argument
        // of an operator or of this file's function — unless that parameter is declared `Atom` or
        // `Expression`, which takes the term. A builtin's argument is a term position too (it takes
        // atoms — `(superpose $u)` enumerates the tuple, it does not want it reduced), and quotes
        // and pattern-binding forms are not entered.
        fun walk(a: Atom): Atom = when (a) {
            is Variable -> if (a.name == v.name) { forced = true; Expression(Symbol(Predefined.FORCE), a) } else a
            is Expression -> {
                val head = a.atoms.firstOrNull()
                val headName = (head as? Symbol)?.name
                when {
                    head == null -> a
                    // a function VALUE applied: its parameter types are not known here
                    head is Variable -> a
                    head == PredefinedAtoms.QUOTE || headName == Predefined.QUOTE -> a
                    headName != null && (headName in PATTERN_BINDING_HEADS || headName.startsWith("match")) -> a
                    headName != null && headName !in patterns && isReducibleName(headName) -> a
                    // this file's function: a parameter it declares `Atom`/`Expression` takes the term
                    headName != null && headName in patterns -> {
                        val terms = literalAtomParams[headName].orEmpty() + literalExpressionParams[headName].orEmpty()
                        a.copy(atoms = listOf(head) + a.atoms.drop(1).mapIndexed { i, arg -> if (i in terms) arg else walk(arg) })
                    }
                    else -> a.copy(atoms = listOf(if (head is Expression) walk(head) else head) + a.atoms.drop(1).map { walk(it) })
                }
            }
            else -> a
        }
        val body = walk(expression.atoms[3])
        if (!forced) return null
        return expression.copy(atoms = listOf(expression.atoms[0], v, expression.atoms[2], body)).also { chainLets += it }
    }

    private fun rewriteExpressionArguments(expression: Expression): Expression {
        val data = if (dynamicHeads.isEmpty()) emptySet() else dataSlotsOf(expression)
        return expression.copy(atoms = expression.atoms.mapIndexed { i, arg ->
            if (i in data) {
                dataDepth++
                try { rewriteAtom(arg) } finally { dataDepth-- }
            } else rewriteAtom(arg)
        })
    }

    /**
     * Whether turning this head into a `Special` would produce a form the grounded operator
     * cannot serve. `div`, `mod`, `and`, … are words, so a program may define its own function of
     * the same name at another arity (`(= (div $x $y $accum) …)` next to the grounded `div/2`).
     * Left a `Symbol`, such a call resolves like any other application; as a `Special` the
     * resolver would mark it inert data.
     */
    private fun isOutOfShapeAsSpecial(expression: Expression): Boolean =
        mkSpecialFromSymbol(expression).isMisappliedSpecial()

    private fun mkSpecialFromSymbol(expression: Expression): Expression {
        val atoms = expression.atoms.mapIndexed { index, atom ->
            if (index == 0) {
                val name = (atom as Symbol).name
                Special(specialAliases[name] ?: name)
            } else {
                atom
            }
        }
        return expression.copy(atoms = atoms)
    }

    private fun rewriteTopLevelExpression(expression: Expression) {
        when ((expression.atoms[0] as? Special)?.value) {
            Predefined.PATTERN -> {
                val pattern = expression.atoms[1] as? Expression
                val head = pattern?.atoms?.getOrNull(0) as? Symbol
                if (head != null) {
                    val list = patterns.getOrPut(head.name) { mutableListOf() }
                    // Guard this clause's reduction by source position only if a `!`-run precedes
                    // it (else -1 = always visible). `factCount` is the storeIndex this fact gets.
                    val ordinal = if (runs.isNotEmpty()) factCount else -1
                    // `unify` is lowered in its own top-down pass first: it is the one form whose
                    // rewrite depends on which variables are already in scope, and the clause head
                    // is what seeds that scope. See [lowerUnify].
                    val body = lowerUnifyForms(expression.atoms[2], varNamesIn(pattern).toSet())
                    list.add(Pattern(pattern, rewriteAtom(body), ordinal, raw = expression.atoms[2]))
                }
                // Every `(= lhs rhs)` is also a space fact ("rules live as space atoms"), so
                // runtime `match &self (= …)` queries and JettaCallSite dispatch find it by
                // unification. A head that is not a Symbol gets only the space fact.
                addAsFact(expression)
            }

            Predefined.TYPE -> {
                val symbol = expression.atoms[1] as? Symbol
                if (symbol != null) {
                    // Record which parameters were written LITERALLY as `Atom` before `asType()`
                    // erases every unknown type to the same thing — see [literalAtomParams].
                    literalAtomParams[symbol.name] = literalAtomIndices(expression.atoms[2])
                    literalExpressionParams[symbol.name] = literalAtomIndices(expression.atoms[2], "Expression")
                    if (declaresAtomResult(expression.atoms[2])) literalAtomResults += symbol.name
                    typeInfo[symbol.name] = rewriteAtom(expression.atoms[2]).asType()
                }
                // Every type is also a space fact, visible to runtime `get-type`/`get-doc`. The RAW
                // expression is stored, so an arrow stays a readable `(-> …)` rather than the
                // type-erased ATOM `rewriteAtom` produces.
                addAsFact(expression)
            }

            Predefined.ANNOTATION -> {
                val symbol = expression.atoms[1] as? Symbol
                if (symbol != null) annotations[symbol.name] = expression.atoms.drop(2)
                // Also a space fact, so `get-doc` can query documentation at runtime.
                addAsFact(expression)
            }

            else -> addAsFact(expression)
        }
    }

    private fun addAsFact(expression: Expression) {
        space.add(expression)
        ownAtomsCollector?.add(expression)
        factCount++
    }

    private fun rewriteTopLevelRun(run: Run) {
        runWatermarks.add(factCount)
        // A run has no enclosing clause, so every variable in a `unify` it contains is free.
        runs.add(rewriteAtom(lowerUnifyForms(run.expression, emptySet())))
    }

    /**
     * Lower a type-position atom to a [GroundedType] / [ArrowType]. Everything that isn't a
     * known ground type — user types (`Either`, `Pair $a $b`), `%Undefined%`, type variables —
     * erases to [GroundedType.ATOM], i.e. `Object` on the JVM.
     */
    private fun Atom.asType(): Atom =
        when (this) {
            is Symbol -> when (name) {
                "Int" -> GroundedType.INT
                "Long" -> GroundedType.LONG
                "Double" -> GroundedType.DOUBLE
                "Boolean", "Bool" -> GroundedType.BOOLEAN
                "String" -> GroundedType.STRING
                "Unit" -> GroundedType.UNIT
                "Atom" -> GroundedType.ATOM
                "Any" -> GroundedType.ANY
                "Expression" -> GroundedType.EXPRESSION
                "List" -> GroundedType.LIST
                "Nothing" -> GroundedType.NOTHING
                "Space" -> GroundedType.SPACE
                else -> GroundedType.ATOM
            }
            is ArrowType -> ArrowType(types = types.map { it.asType() })
            is Variable -> GroundedType.ATOM
            is Expression -> GroundedType.ATOM
            else -> GroundedType.ATOM
        }

    companion object {
        private const val MAX_HOLD_ROUNDS = 8

        /**
         * Forms (as [rewriteAtom] leaves them) that bind variables in a pattern of their own; a held
         * parameter inside one is not rewritten — see [holdMetaParams]. `match…` is matched by prefix.
         */
        private val PATTERN_BINDING_HEADS = setOf(
            "let", "let*", "unify", "unifyMatch", "letMatch", "case", "chain", "sealed", "atom-subst",
            Predefined.LAMBDA,
        )

        const val MAIN = "__main"

        private const val ADD_ATOM = "add-atom"
        private val SPACE_EDITS = setOf(ADD_ATOM, "remove-atom")
        private const val SUPERPOSE = "superpose"
        private const val COLLAPSE = "collapse"
        private const val UNION_ATOM = "union-atom"

        /** Minimal-MeTTa forms the reference steps through, which we evaluate in one go. */
        private val MINIMAL_METTA_STEPS = setOf("function", "chain", "eval", "evalc", "return", "metta")

        /**
         * Grounded operations that answer a term they BUILT, not reduced — see [forceLetTemplate].
         * Not the multiset operations: they combine COLLAPSED result tuples, whose elements are
         * values already.
         */
        private val TERM_BUILDERS = setOf("cons-atom", "cdr-atom", "car-atom", "atom-subst", "sealed")

        /** Compiler-internal builtin (see [net.singularity.jetta.runtime.JettaProgram] `set-watermark!`)
         *  that sets the ordered-top-level per-run visibility cutoff. */
        const val SET_WATERMARK = "set-watermark!"
    }
}