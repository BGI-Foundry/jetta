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
     * INERT (`JvmMethod.inertAtomParams`): what such an argument holds is data, not a call — see
     * [dynamicHeads]. Defaults to none.
     */
    private val inertParamsOf: (String) -> Set<Int> = { emptySet() },
    /**
     * The parameter indices at which a builtin or a linked function takes the TERM in the
     * reference (`JvmMethod.termParams`, beside the inert ones). A held meta parameter or a term a
     * `let` binds is not forced there — see [heldMetaParams] and [forceLetTemplate].
     */
    private val termParamsOf: (String) -> Set<Int> = inertParamsOf,
    /**
     * Whether a runtime builtin takes over a definition of [name] at that arity (the stdlib's own
     * `collapse` rule): such a definition is never called, so its parameters say nothing about
     * how its callers pass arguments. See `Context.isShadowedByRuntime`.
     */
    private val isShadowedByRuntime: (String, Int) -> Boolean = { _, _ -> false },
) : Rewriter {
    private val typeInfo = mutableMapOf<String, Atom>()
    private val metaUses = MetaUseWalker(::isCalledDefinition, isReducibleName, termParamsOf)
    private val unifyLowering = UnifyLowering(metaUses, isReducibleName)
    private val matchTemplates =
        MatchTemplateLowering({ it in declaredHeads }, isReducibleName, ::isMultivaluedFunction, ::rewriteAtom)

    /**
     * Per function, the parameter indices its `(: f (-> …))` declaration writes literally as `Atom`
     * — hyperon's meta-type for "pass the term, do not reduce it". Read off the declaration because
     * `asType()` also erases unknown types (`Number`, a user type) to `Atom` in [typeInfo].
     * Travels to codegen via `FunctionDefinition.declaredAtomParams` → `JvmMethod.templateAtomParams`.
     */
    private val literalAtomParams = mutableMapOf<String, Set<Int>>()

    /** As [literalAtomParams], for the meta-type `Expression`. Read only by [heldMetaParams]. */
    private val literalExpressionParams = mutableMapOf<String, Set<Int>>()

    /** Functions whose declaration writes the RESULT type literally as `Atom` — see [heldMetaParams]. */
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
     * A call to one is wrapped in `(__reduce …)` (see `Evaluation.__reduce`), which asks the
     * space when the call runs. Heads defined by a builtin or a linked module are excluded.
     */
    private var dynamicHeads = emptySet<String>()

    /** Heads this file defines by a top-level `=` rule — see [ruleHeads]. */
    private var declaredHeads = emptySet<String>()

    /** Heads whose `(eval (h …))` is taken as ONE rewrite — see [steppedEvalHeads]. */
    private var steppedHeads = emptySet<String>()

    /** Depth of positions whose content is DATA — a rule's text, an inert argument, a pattern. */
    private var dataDepth = 0

    override fun rewrite(source: ParsedSource): ParsedSource {
        val code = declareLiteralRuleAdds(source.code, isReducibleName)
        val heads = ruleHeads(code, isReducibleName)
        declaredHeads = heads.declared
        dynamicHeads = if (isReducibleName(Predefined.REDUCE)) heads.dynamic else emptySet()
        steppedHeads = if (isReducibleName(Predefined.EVAL_STEP)) steppedEvalHeads(code) else emptySet()
        code.forEach {
            when (it) {
                is Expression -> rewriteTopLevelExpression(it)
                is Run -> rewriteTopLevelRun(it)
                else -> TODO()
            }
        }
        val functions = mkFunctions()
        val mainPart = if (runs.isNotEmpty()) mkMain() else listOf()
        return ParsedSource(source.filename, functions + mainPart)
    }

    /**
     * Heads `h` for which `(eval (h …))` is compiled as minimal MeTTa's ONE rewrite (`__eval-step`):
     * `(eval (ff))` with `(= (ff) (gg))` answers `(gg)`, not what `(gg)` reduces to, and the
     * arguments are substituted unevaluated (`(eval (g (h)))` → `(* (h) 3)`). The decision is
     * static: every top-level rule of `h` in this file is ordinary, i.e. no minimal-MeTTa step
     * (`function`, `chain`, `eval`, …) in its body. A body built of those is still run to a value,
     * as `function`/`chain`/`return` are compiled — the divergence that remains (h13). A head a
     * builtin shadows keeps its builtin.
     */
    private fun steppedEvalHeads(code: List<Atom>): Set<String> {
        val ordinary = mutableMapOf<String, Boolean>()
        for (form in code) {
            val rule = form as? Expression ?: continue
            if ((rule.atoms.firstOrNull() as? Special)?.value != Predefined.PATTERN || rule.atoms.size != 3) continue
            val lhs = rule.atoms[1] as? Expression ?: continue
            val name = lhs.headName() ?: continue
            val plain = !isShadowedByRuntime(name, lhs.atoms.size - 1) &&
                !rule.atoms[2].anyInExpressions { it is Symbol && it.name in MINIMAL_METTA_STEPS }
            ordinary[name] = ordinary.getOrDefault(name, true) && plain
        }
        return ordinary.filterValues { it }.keys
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

    /**
     * Pass a meta-typed argument as the TERM and evaluate it where the body needs its value.
     *
     * The reference substitutes an argument whose parameter is declared `Expression` or `Atom`
     * unevaluated into the body, so it is reduced in a value position and left alone in a term
     * position: an inert parameter of the callee, a `quote`, or the result of an `Atom`-result
     * function (`(: q (-> Atom Atom)) (= (q $x) $x) !(q (+ 1 2))` answers `(+ 1 2)`). Here each
     * VALUE occurrence of a held parameter becomes `(__force $x)` (see `Evaluation.__force`),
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
    private fun heldMetaParams(): Map<String, Set<Int>> {
        // Without the runtime's `__force` registered (a bare resolver in a test) nothing can
        // evaluate a held term, so nothing is held.
        if (!isReducibleName(Predefined.FORCE)) return emptyMap()
        // A held parameter of a function in THIS file is a term position for its callers, and
        // that can make one of THEIR `Atom` parameters held in turn — so decide to a fixpoint. The
        // sets only grow, and each is bounded by its declaration.
        var held = mapOf<String, Set<Int>>()
        repeat(MAX_HOLD_ROUNDS) {
            val next = patterns.keys.filter(::isCalledDefinition).associateWith { heldParamsOf(it, held) }
                .filterValues { it.isNotEmpty() }
            if (next == held) return@repeat
            held = next
        }
        return held
    }

    /** A function of this file that a call to [name] reaches, i.e. not one a builtin shadows. */
    private fun isCalledDefinition(name: String): Boolean {
        val clauses = patterns[name] ?: return false
        return clauses.none { isShadowedByRuntime(name, it.pattern.atoms.size - 1) }
    }

    /** Rewrites each VALUE use of a [held] parameter to `(__force $x)` — see [heldMetaParams]. */
    private fun forceHeldParams(held: Map<String, Set<Int>>) {
        for ((name, chosen) in held) {
            val atomResult = name in literalAtomResults
            patterns[name] = patterns.getValue(name).mapTo(mutableListOf()) { clause ->
                val forced = chosen.mapTo(mutableSetOf()) { (clause.pattern.atoms[it + 1] as Variable).name }
                val value = metaUses.walkMetaUses(clause.value, true, atomResult, held) { v, isTerm ->
                    if (!isTerm && v.name in forced) Expression(Symbol(Predefined.FORCE), v) else v
                }
                // A forced value is a bag, so a `superpose` tuple holding one becomes a union.
                clause.copy(value = unionSuperposeDeep(value))
            }
        }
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
            if (clauses.any { c -> c.raw == null || c.raw.anyInExpressions { it is Symbol && it.name in MINIMAL_METTA_STEPS } }) continue
            if (annotations[name].orEmpty().contains(PredefinedAtoms.MULTIVALUED)) continue
            if (!clausesAreMutuallyExclusive(clauses.map { it.pattern })) continue
            if ((typeInfo[name] as? ArrowType)?.types?.dropLast(1)?.any { it is ArrowType } == true) continue
            patterns[name] = clauses.mapTo(mutableListOf()) { c ->
                if (c.raw is Expression) c.copy(value = quoteAtom(c.raw)) else c
            }
        }
    }

    /** One round of [heldMetaParams] for [name], given what is [held] so far. */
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
            metaUses.walkMetaUses(clause.value, true, atomResult, held, { uses.opaqueNames += it }) { v, isTerm ->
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

    private fun mkFunctions(): List<Atom> {
        // A head whose rules change at run time is not compiled: its rules stay facts and every
        // call to it is a `__reduce` — see [dynamicHeads].
        dynamicHeads.forEach { patterns.remove(it) }
        templateAtomResultBodies()
        val held = heldMetaParams()
        forceLetTemplates(held)
        forceHeldParams(held)
        val relationalCallees = relationalCallees(patterns.mapValues { (_, list) -> list.map { it.pattern to it.value } }, runs)
        return patterns.map { (name, list) ->
            if (isDirectCall(list)) {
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
                // (JettaCallSite.reduceOrInert) that can bind it. See relationalCallees.
                if (!clausesAreMutuallyExclusive(list.map { it.pattern }) ||
                    (!returnsGroundedValue(arrowType) && name in relationalCallees)
                ) {
                    enforceMultivaluedAnn(name)
                }
                FunctionDefinition(
                    name,
                    params,
                    arrowType,
                    Match(list.mapIndexed { branchIndex, it ->
                        val (body, bindings) = lowerClauseBody(it.pattern, it.value, branchIndex)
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

    private fun enforceMultivaluedAnn(name: String) {
        val list = annotations.getOrPut(name) { listOf() }.toMutableList()
        list.add(PredefinedAtoms.MULTIVALUED)
        annotations[name] = list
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

    /**
     * minimal MeTTa's explicit evaluation bracket. `(function X)` reduces X one step at a time
     * until it becomes `(return $v)`, and yields that `$v`. Both halves are rewritten away
     * (to identity).
     */
    private val FUNCTION_KEYWORD = "function"
    private val RETURN_KEYWORD = "return"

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

    /**
     * Whether [name] is a multivalued (List-returning) function: one [mkFunctions] compiles to a
     * [Match] rather than a direct call (see [isDirectCall]).
     */
    private fun isMultivaluedFunction(name: String): Boolean {
        val list = patterns[name] ?: return false
        return !isDirectCall(list)
    }

    /** A single clause binding each argument to a distinct variable compiles to a direct call. */
    private fun isDirectCall(clauses: List<Pattern>): Boolean = clauses.size == 1 && isPlainClause(clauses[0].pattern)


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
        if (func.isQuoteHead()) return expression
        // A source `quote` holds its argument and keeps its wrapper (the reference's
        // `(: quote (-> Atom Atom))` + `(= (quote $atom) NotReducible)`): `(quote (+ 1 2))`
        // answers itself. So it becomes the internal quote of the whole term.
        if (func is Symbol && func.name == Predefined.QUOTE && expression.atoms.size == 2) {
            return Expression(PredefinedAtoms.QUOTE, expression, position = expression.position)
        }
        if (func is Symbol && func.name == "match") return matchTemplates.rewriteMatchCall(expression)
        if (func is Symbol && func.name == EVAL_KEYWORD && expression.atoms.size == 2 &&
            expression.atoms[1].headName() in steppedHeads
        ) {
            return Expression(Symbol(Predefined.EVAL_STEP, position = func.position), expression.atoms[1], position = expression.position)
        }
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
            return rewriteAtom(let).also { if (it is Expression) chainLets += it }
        }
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
     * takes its element's bag whole, so `(superpose ((1 (superpose (a b))) (2 c)))` is
     * `(1 a) (1 b) (2 c)`. A tuple of data only (`(a b c)`, `((a b) (c d))`) is left alone.
     */
    private fun unionSuperpose(expression: Expression): Expression? {
        val head = expression.atoms[0] as? Symbol ?: return null
        if (head.name != SUPERPOSE || expression.atoms.size != 2) return null
        val tuple = expression.atoms[1] as? Expression ?: return null
        // `(superpose (f …))` superposes what the CALL answers — a tuple only once it has run.
        if (tuple.atoms.isEmpty() || isCall(tuple) || !tuple.atoms.any(::holdsCall)) return null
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
        if (atom.atoms[0].isAnyQuoteHead()) return atom
        val inner = atom.copy(atoms = atom.atoms.map { unionSuperposeDeep(it) })
        return if (isReducibleName(Predefined.SUPERPOSE_VALUE)) unionSuperpose(inner) ?: inner else inner
    }

    /** A call to a function of this file, a builtin or a linked one — not a data tuple. */
    private fun isCall(atom: Atom): Boolean {
        val name = atom.headName() ?: return false
        return name in declaredHeads || isReducibleName(name)
    }

    /** [atom] is a call or a tuple holding one outside a quote: `(1 (superpose (a b c)))`. */
    private fun holdsCall(atom: Atom): Boolean =
        isCall(atom) || atom is Expression && atom.atoms.isNotEmpty() && !atom.atoms[0].isAnyQuoteHead() &&
            atom.atoms.any(::holdsCall)

    /** The `let`s made from a `chain`, by identity — see [forceLetTemplate]. */
    private val chainLets = java.util.Collections.newSetFromMap(java.util.IdentityHashMap<Expression, Boolean>())

    /** Applies [forceLetTemplate] to every `let` in the rule bodies and the runs, innermost first. */
    private fun forceLetTemplates(held: Map<String, Set<Int>>) {
        if (!isReducibleName(Predefined.FORCE)) return
        for (entry in patterns) entry.setValue(entry.value.mapTo(mutableListOf()) { it.copy(value = forceLets(it.value, held)) })
        runs.replaceAll { forceLets(it, held) }
    }

    private fun forceLets(atom: Atom, held: Map<String, Set<Int>>): Atom = when (atom) {
        is Lambda -> forceLets(atom.body, held).let { if (it === atom.body) atom else atom.copy(body = it) }
        is Expression -> if (atom.atoms.isEmpty() || atom.atoms[0].isAnyQuoteHead()) atom else {
            val atoms = atom.atoms.map { forceLets(it, held) }
            val inner = if (atoms.indices.all { atoms[it] === atom.atoms[it] }) atom else atom.copy(atoms = atoms)
            if (atom in chainLets) inner else forceLetTemplate(inner, held) ?: inner
        }
        else -> atom
    }

    /**
     * A `let` template is REDUCED after substitution: `(let $x (cons-atom + (1 2)) $x)` answers 3
     * and `(… (foo $x))` answers `(foo 3)` at the reference. A compiled template uses the
     * VALUE as it was bound, which is right whenever that value is already a normal form — what any
     * call answers — so only a value that can be an UNREDUCED term is forced where the template
     * uses it: a term built by a grounded operation ([TERM_BUILDERS]) or the result of a function
     * that declares its result `Atom`. Where the template needs the value is what [MetaUseWalker]
     * tells for a held parameter, with a builtin's reference term positions ([termParamsOf]). Not a
     * `let` made from a `chain`: minimal MeTTa's `(function (chain (cons-atom + (1 2)) $x (return $x)))`
     * answers the term `(+ 1 2)`.
     */
    private fun forceLetTemplate(expression: Expression, held: Map<String, Set<Int>>): Expression? {
        if (expression.headName() != LetRewriter.LET_KEYWORD || expression.atoms.size != 4) return null
        val v = expression.atoms[1] as? Variable ?: return null
        val source = expression.atoms[2].headName() ?: return null
        if (source !in TERM_BUILDERS && source !in literalAtomResults) return null
        var forced = false
        val body = metaUses.walkMetaUses(expression.atoms[3], true, false, held) { u, isTerm ->
            if (!isTerm && u.name == v.name) { forced = true; Expression(Symbol(Predefined.FORCE), u) } else u
        }
        if (!forced) return null
        // A forced value is a bag, so a `superpose` tuple holding one becomes a union.
        return expression.copy(atoms = listOf(expression.atoms[0], v, expression.atoms[2], unionSuperposeDeep(body)))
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
                    // is what seeds that scope. See `UnifyLowering.lowerUnify`.
                    val body = unifyLowering.lowerUnifyForms(expression.atoms[2], pattern.variableNames().toSet())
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
        runs.add(rewriteAtom(unifyLowering.lowerUnifyForms(run.expression, emptySet())))
    }

    companion object {
        private const val MAX_HOLD_ROUNDS = 8

        const val MAIN = "__main"

        /** hyperon's minimal-MeTTa sequencing primitive; rewritten onto `let`. */
        internal const val CHAIN_KEYWORD = "chain"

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