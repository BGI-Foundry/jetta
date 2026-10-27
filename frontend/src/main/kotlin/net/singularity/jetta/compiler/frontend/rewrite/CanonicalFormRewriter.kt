package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.getJvmClassName
import net.singularity.jetta.compiler.frontend.resolve.isMultivalued
import net.singularity.jetta.compiler.frontend.resolve.isShadowedByRuntime

class CanonicalFormRewriter(
    private val context: Context,
) : Rewriter {
    companion object {
        // Non-determinism barriers: grounded functions that consume the whole bag of each
        // argument (e.g. `assertEqual` compares full bags as multisets). A multivalued call in
        // their argument position is passed as a List rather than lifted into a map/flat-map.
        private val BARRIER_FUNCTIONS = setOf("collapse", "assertEqual", "assertEqualToResult", "msort", "once", "unique")
    }

    private var variableCount = 0
    private var functionCount = 0
    private val multivaluedCalls: MutableMap<Int, Int> = mutableMapOf()
    private val multivaluedCallsInverse: MutableMap<Int, MutableList<Pair<Int, Expression>>> = mutableMapOf()
    private val multivaluedAtoms: MutableSet<Int> = mutableSetOf()
    private val functions = mutableListOf<FunctionDefinition>()

    override fun rewrite(source: ParsedSource): ParsedSource {
        val result = mutableListOf<Atom>()
        source.code.map { functions.add(it as FunctionDefinition) }
        var i = 0
        while (i < functions.size) {
            val def = functions[i]
            val expression = def.copy(body = rewriteFunction(source.getJvmClassName(), def), position = def.position)
            result.add(expression)
            i++
        }

        // clean up
        multivaluedCalls.clear()
        multivaluedCallsInverse.clear()
        multivaluedAtoms.clear()
        functions.clear()

        return ParsedSource(source.filename, result)
    }

    private fun rewriteFunction(owner: String, functionDefinition: FunctionLike): Atom =
        if (functionDefinition is FunctionDefinition && functionDefinition.name != FunctionRewriter.MAIN) {
            when (val body = functionDefinition.body) {
                is Match -> {
                    Match(
                        branches = body.branches.map { branch ->
                            val newBody = extractIfStatementsIfNeeded(owner, branch.body, root = true)
                            collectNonDeterministicAtomsRecursively(newBody, functionDefinition, newBody.id)
                            val rewritten = rewriteAtom(newBody)
                                    multivaluedCalls.clear()
                            multivaluedCallsInverse.clear()
                            multivaluedAtoms.clear()
                            MatchBranch(branch.cond, rewritten, branch.destructuredBindings, branch.sourceOrdinal)
                        },
                        returnType = body.returnType,
                        position = body.position
                    )
                }
                else -> {
                    val newBody = extractIfStatementsIfNeeded(owner, body, root = true)
                    // Scope registrations to the body's own id, as for match branches: a body
                    // that is a single multivalued call (`(= (green $x) (frog $x))`) is looked
                    // up by that id in rewriteExpression.
                    collectNonDeterministicAtomsRecursively(newBody, functionDefinition, newBody.id)
                    rewriteAtom(newBody)
                }
            }
        } else functionDefinition.body

    private fun extractIfStatementsIfNeeded(owner: String, atom: Atom, root: Boolean): Atom {
        when (atom) {
            is Expression -> {
                if (atom.atoms.isEmpty()) {
                    return atom
                }
                if (!root && atom.isIfForm() && atom.checkIsNonDeterministicRecursively()) {
                    val functionName = mkFunctionName(functionCount++)
                    val (params, arrowType) = extractVariables(atom)
                    val def = FunctionDefinition(
                        functionName,
                        params,
                        arrowType,
                        atom,
                        annotations = mutableListOf(PredefinedAtoms.MULTIVALUED),
                    )
                    functions.add(def)
                    context.resolveFunctionDefinition(owner, def)
                    val result = Expression(Symbol(functionName), *params.toTypedArray(), position = atom.position)
                    result.resolved = context.resolve(functionName)
                    // return function call
                    return result
                } else {
                    return Expression(
                        atoms = atom.atoms.map { extractIfStatementsIfNeeded(owner, it, false) },
                        type = atom.type,
                        id = atom.id,
                        resolved = atom.resolved,
                        position = atom.position
                    )
                }
            }

            else -> return atom
        }
    }

    private fun extractVariables(atom: Atom): Pair<List<Variable>, ArrowType> {
        fun extractVariablesRecursively(atom: Atom, variables: MutableMap<String, Variable>) {
            when (atom) {
                is Variable -> {
                    variables[atom.name] = atom
                }

                is Expression -> atom.atoms.forEach { extractVariablesRecursively(it, variables) }
                else -> {}
            }
        }

        val variables = mutableMapOf<String, Variable>()
        extractVariablesRecursively(atom, variables)
        val variablesList = variables.values.toList()
        // A captured variable, or the lifted `if` itself, may have no inferred type; it is then
        // `Atom`, the dynamic top type, passed as a reference.
        return variablesList to ArrowType(
            variablesList.map { it.type ?: GroundedType.ATOM } + (atom.type ?: GroundedType.ATOM)
        )
    }

    private fun mkFunctionName(i: Int): String = "__f$i"

    private fun Atom.isIf(): Boolean = (this is Special && this.value == Predefined.IF)

    /**
     * A complete `if` — condition and both arms. A partially applied one (`(if $c)`) is data;
     * see [isMisappliedSpecial].
     */
    private fun Expression.isIfForm(): Boolean = atoms[0].isIf() && !isMisappliedSpecial()

    /**
     * Rewrite the LAMBDA arguments of a lifted call, leaving the call itself alone.
     *
     * A lifted call is spliced into the `map?`/`flat-map?` node verbatim, so multivalued calls
     * inside its lambda arguments need their own lifts — e.g. the else-lambda of `unify` in
     * `(chain (unify $d True A (chain (eval …) $i $i)) $r $r)`.
     *
     * Rewriting the call itself would collapse it to its own lift variable (it is registered in
     * `multivaluedCalls`).
     */
    private fun rewriteLambdaArguments(atom: Expression): Expression {
        var changed = false
        val atoms = atom.atoms.map {
            if (it is Lambda) {
                val rewritten = rewriteAtom(it)
                if (rewritten !== it) changed = true
                rewritten
            } else it
        }
        return if (changed) atom.copy(atoms = atoms) else atom
    }

    private fun rewriteAtom(atom: Atom): Atom =
        when (atom) {
            is Expression -> {
                if (atom.atoms.isEmpty()) atom
                else if (atom.isIfForm()) rewriteIf(atom)
                else rewriteExpression(atom)
            }

            // A lambda body (a desugared `let`, or an explicit `\`) is rewritten with the
            // registrations collected for the lambda's scope.
            is Lambda -> atom.copy(body = rewriteAtom(atom.body))

            else -> atom
        }

    /*
    Consider following program:

    ```
    (@ foo multivalued)
    (= (foo) (seq 1 2 3))

    (: f (-> Int Int))
    (= (f $x) (+ $x 1))

    (@ bar multivalued)
    (= (bar $x) (f (foo)))
    ```

    `(f (foo))` will be rewritten to
    `(map? (\ ($x1) (f $x1)) (foo))`


    in the case of
    ```
    (: f (-> Int Int Int))
    (= (f $x $y) (+ $x $y))
    ```
    `(f (foo) (foo))` will be rewritten to
    `(flat-map? (\ ($x1) -> (map? (\ ($y1) (f $x1 $y1)) (foo))) (foo))`

    but
    `(f 2 (foo))` will be rewritten to
    `(map? (\ ($x1) (f 2 $x1)) (foo))`
     */
    private fun rewriteExpression(expression: Expression): Atom {
        if (expression.atoms.isEmpty()) return expression

        fun createMaps(
            replacement: List<Pair<Int, Expression>>,
            expression: Atom,
            op: Atom = PredefinedAtoms.MAP_
        ): Atom {
            if (replacement.isEmpty()) return expression
            val funcName = (replacement[0].second.atoms[0] as Symbol).name
            return createMaps(
                replacement.drop(1), Expression(
                    op,
                    Lambda(
                        listOf(mkVariable(replacement[0].first, expression.position)),
                        getArrayTypeForFunc(op, funcName),
                        expression,
                        position = expression.position
                    ),
                    rewriteLambdaArguments(replacement[0].second),
                    position = expression.position
                ),
                op = PredefinedAtoms.FLAT_MAP_
            )
        }
        if (!expression.isNonDeterministic()) return expression

        // A multivalued COMPOUND argument — `(And C1 C2)` with multivalued C1/C2 — is not a
        // registered leaf call; the parent is lifted over its result bag:
        // `(ift (And …) T)` → `flat-map?(\$c. (ift $c T), (And …))`. Such arguments are
        // replaced by a fresh variable and lifted below. Under a barrier they are passed whole.
        val isBarrierParent = (expression.atoms.getOrNull(0) as? Symbol)?.name in BARRIER_FUNCTIONS
        // Inert-ATOM parameters (`get-type`, JvmMethod.inertAtomParams) take the unreduced
        // term, so such an argument is never lifted: `(get-type (Mortal Plato))` must see
        // `(Mortal Plato)`, not its reductions.
        val inertParams = (expression.atoms.getOrNull(0) as? Symbol)?.name
            ?.let { context.resolve(it)?.jvmMethod?.inertAtomParams } ?: emptySet()
        val compoundLifts = mutableListOf<Triple<Int, Atom, Atom?>>()
        fun rewriteOrLift(atom: Atom): Atom {
            multivaluedCalls[atom.id]?.let { return mkVariable(it, expression.position) }
            // Lift a non-deterministic ARGUMENT out of this call and apply the call per element
            // of its result bag: a multivalued-head compound (`(And (prevents …) (makes …))`), or
            // a scalar-headed argument multivalued by composition (`(s-tv (TV $a))`). A
            // registered leaf call was handled above, so nothing is lifted twice.
            if (!isBarrierParent
                && atom is Expression
                && atom.isNonDeterministic()
                && atom.atoms.isNotEmpty()
                // A Lambda head is an applied `let` whose result is a bag.
                && (atom.atoms[0] is Symbol || atom.atoms[0] is Lambda)
                // A scalar barrier call (`(collapse …)`) is flagged for its arguments' lifts but
                // answers one value; a bag-answering barrier (`unique`) is still lifted.
                && !isScalarBarrierCall(atom)
            ) {
                // Flagged non-deterministic is not the same as answering a bag: a scalar builtin
                // head (`car-atom`) rewrites to `(car-atom $v0)`, one value bound by this call's lift.
                val rewritten = rewriteAtom(atom)
                if (!yieldsBag(rewritten)) return rewritten
                val v = variableCount++
                compoundLifts.add(Triple(v, rewritten, atom.type))
                return mkVariable(v, expression.position)
            }
            return rewriteAtom(atom)
        }

        // A self-registered call is normally collapsed to its bound variable (the tail-call
        // case: `(lookup $key $rest)` → `map?(\$v. $v) (lookup …)`). If it also has nested
        // multivalued calls scoped under it — `(ev $body (Cons (Bind $x (ev $e $env)) $env))` —
        // those are lifted out and substituted into the call, which becomes the innermost body.
        val selfVar = multivaluedCalls[expression.id]
        val scopedLifts = multivaluedCallsInverse[expression.id]
        val hasNestedLifts = scopedLifts != null && scopedLifts.any { it.second.id != expression.id }
        val body = if (selfVar != null && !hasNestedLifts) {
            mkVariable(selfVar, expression.position)
        } else Expression(
            atoms = expression.atoms.mapIndexed { i, a ->
                // Leave an inert-ATOM argument raw (no lift, no map?-rewrite) — see [inertParams].
                if (i >= 1 && (i - 1) in inertParams) a else rewriteOrLift(a)
            },
            position = expression.position
        )
        // When the body itself yields a bag the innermost lift must FLAT_MAP_; for a single
        // value it is MAP_.
        val bodyCallsMultivalued = yieldsBag(body)
        // Compound-argument lifts go innermost, where the compound's leaf-call variables are
        // bound, so a variable bound inside the compound is in scope for the enclosing call:
        // `flat-map?(\$v3. (ift $v3 (stop $z)), (And $v1 $v2))`. The leaf calls wrap outside
        // via createMaps.
        var inner: Atom = body
        compoundLifts.forEachIndexed { idx, (v, source, type) ->
            // Every wrap but the innermost flat-maps, giving a cartesian product:
            // `flat-map?(\$b. map?(\$a. (min $a $b), A), B)`.
            val op = if (idx == 0 && !bodyCallsMultivalued) PredefinedAtoms.MAP_ else PredefinedAtoms.FLAT_MAP_
            inner = Expression(
                op,
                Lambda(
                    listOf(mkVariable(v, expression.position)),
                    liftLambdaType(op, type),
                    inner,
                    position = expression.position
                ),
                source,
                position = expression.position
            )
        }
        var result: Atom = inner
        // A self-registered call with nested lifts is the substituted body; drop its own
        // identity-lift.
        val replacement = if (selfVar != null && hasNestedLifts)
            scopedLifts!!.filter { it.second.id != expression.id }
        else scopedLifts
        if (!replacement.isNullOrEmpty()) {
            val innermostOp = if (compoundLifts.isNotEmpty() || bodyCallsMultivalued)
                PredefinedAtoms.FLAT_MAP_ else PredefinedAtoms.MAP_
            // Reversed so the left-most multivalued call is the outermost loop — left-to-right
            // evaluation as in the reference: `(pair (bin) (bin))` → `((A A)(A B)(B A)(B B))`.
            // Nesting order also decides which conjunct binds a shared variable first.
            result = createMaps(replacement.reversed(), inner, innermostOp)
        }
        return result
    }

    // Lambda type for a lift: it takes one element of the bag and returns a bag (FLAT_MAP_) or
    // one element (MAP_). Provisional — re-resolution re-types the lambda from its body.
    private fun liftLambdaType(op: Atom, type: Atom?): ArrowType {
        val t = type ?: GroundedType.ATOM
        val elementType = if (t is SeqType) t.elementType else t
        return ArrowType(elementType, if (op == PredefinedAtoms.FLAT_MAP_) SeqType(elementType) else elementType)
    }

    /*
    `(if (c $x1 $x2) (b1 $x1 $x3) (b2 $x2 $x3))`
    will be transformed in two folds:
    1. Extract function
       (= (__f1 $x1 $x2 $x3)
          (flat-map? (\ ($c1) (if $c1 (b1 $x1 $x3) (b2 $x2 $x3))
       )
    2. Replace if to non-deterministic function call
     */
    private fun rewriteIf(expression: Expression): Atom {
        fun rewriteAndMkSeqIfNeeded(expression: Expression, ind: Int): Atom {
            val other = if (ind == 2) 3 else 2
            // Seq-wrap this arm only if it is scalar. An arm typed SeqType (e.g. a tail
            // `(empty)` / `(superpose …)`, not registered in multivaluedAtoms) is already a List.
            if (!expression.atoms[ind].isNonDeterministic() &&
                expression.atoms[ind].type !is SeqType &&
                expression.atoms[other].isNonDeterministic()
            ) {
                val inner = rewriteAtom(expression.atoms[ind])
                // Provisional element type (ATOM when unknown, e.g. an untyped `nil`); re-resolving
                // the enclosing `if` homogenizes the arms' element types.
                return Expression(
                    Special(Predefined.SEQ), inner,
                    type = SeqType(inner.type ?: GroundedType.ATOM)
                )
            } else {
                return rewriteAtom(expression.atoms[ind])
            }
        }

        val replacement = multivaluedCallsInverse[expression.id]
        if (replacement != null) {
            val funcName = (replacement[0].second.atoms[0] as Symbol).name
            val op = if (
                expression.atoms[2].isNonDeterministic() ||
                expression.atoms[3].isNonDeterministic()
            ) PredefinedAtoms.FLAT_MAP_ else PredefinedAtoms.MAP_
            val newExpression = Expression(
                atoms = listOf(
                    expression.atoms[0],
                    rewriteAtom(expression.atoms[1]),
                    rewriteAndMkSeqIfNeeded(expression, 2),
                    rewriteAndMkSeqIfNeeded(expression, 3)
                ),
                type = expression.type,
                id = expression.id
            )
            return Expression(
                op,
                Lambda(
                    listOf(mkVariable(replacement[0].first, expression.position)),
                    getArrayTypeForFunc(op, funcName),
                    newExpression,
                    position = expression.position
                ),
                replacement[0].second
            )
        }

        // A heterogeneous `if` with no lift of its own: one arm scalar, the other a List —
        // `(if (== …) $v (lookup … $rest))`, the else arm registered at its own scope. A
        // multivalued `-> T` function is physically `List<T>`, so the scalar arm is seq-wrapped
        // and the `if` typed SeqType.
        if (expression.isNonDeterministic()) {
            val thenArm = rewriteAndMkSeqIfNeeded(expression, 2)
            val elseArm = rewriteAndMkSeqIfNeeded(expression, 3)
            val seqType = (thenArm.type as? SeqType)
                ?: (elseArm.type as? SeqType)
                ?: SeqType(expression.type ?: GroundedType.ATOM)
            return Expression(
                atoms = listOf(
                    expression.atoms[0],
                    rewriteAtom(expression.atoms[1]),
                    thenArm,
                    elseArm
                ),
                type = seqType,
                id = expression.id
            )
        }
        return expression
    }

    private fun collectNonDeterministicAtomsRecursively(
        atom: Atom,
        functionDefinition: FunctionLike,
        reducedScopeId: Int? = null,
        // True when [atom] is a direct argument of a non-determinism barrier: a bare
        // multivalued call here is handed over as a List rather than lifted.
        barrierArg: Boolean = false
    ): Boolean {
        // returns closest scope according call parameters
        fun getScopeId(call: Expression): Int =
            call.atoms.drop(1)
                .mapNotNull { it as? Variable }
                .mapNotNull { it.scope?.id }
                .minOrNull()
                ?: functionDefinition.body.id

        var isMultivalued = false
        when (atom) {
            is Expression -> {
                if (atom.atoms.isEmpty()) return false

                // `quote` is a boundary: its contents are inert data, so nothing inside is
                // lifted. Same for `match` below, which owns its result scope.
                if (atom.atoms[0] == PredefinedAtoms.QUOTE) return false

                when (val f = atom.atoms[0]) {
                    is Symbol -> {
                        // The match template is evaluated per result; nothing inside is lifted.
                        if (f.name == "match") {
                            return false
                        }
                        // A rule shadowed by a builtin, or unreachable at this arity, counts as
                        // absent — see [userDefinition] and [isMultivaluedHead].
                        val def = calleeAt(f.name, atom.atoms.size - 1)
                        val userMultivalued = def != null && def.multivalued
                        // A system multivalued function (e.g. `superpose`, `generate`).
                        val systemMultivalued = def == null &&
                                context.resolve(f.name, atom.atoms.size - 1)?.isMultiValued == true
                        if (userMultivalued || systemMultivalued) {
                            // With multivalued sub-calls in its arguments this call is not
                            // registered at the parent scope; the children are scoped to it.
                            val hasMultivaluedArgs = atom.atoms.drop(1).any { arg ->
                                arg is Expression && arg.atoms.isNotEmpty() &&
                                        arg.atoms[0] is Symbol &&
                                        isMultivaluedHead((arg.atoms[0] as Symbol).name, arg.atoms.size - 1)
                            }
                            // A direct barrier argument is handed over whole, not lifted.
                            if (!hasMultivaluedArgs && !barrierArg) {
                                val scopeId = reducedScopeId ?: getScopeId(atom)
                                // User multivalued functions are lifted everywhere, even at the
                                // tail: match-branch destructuring depends on the registration.
                                // System multivalued calls are lifted only in argument position;
                                // at the tail they return their bag directly, with no identity
                                // `(map? (\ ($v) $v) call)`.
                                if (userMultivalued || scopeId != atom.id) {
                                    multivaluedCalls[atom.id] = variableCount
                                    multivaluedCallsInverse.getOrPut(scopeId) { mutableListOf() }
                                        .add(variableCount to atom)
                                    variableCount++
                                }
                                // Non-deterministic whether or not it was lifted: an enclosing
                                // `if` must homogenize, e.g. `(if … (quote …) (empty))`.
                                isMultivalued = true
                            }
                        }
                    }

                    // An Expression head — `((let …))`, a tuple whose element is an application.
                    // `atoms.drop(1)` below never visits it; analyze it as a child of this tuple.
                    is Expression -> {
                        if (collectNonDeterministicAtomsRecursively(f, functionDefinition, atom.id)) {
                            isMultivalued = true
                        }
                    }

                    is Lambda -> {
                        // An applied lambda (a desugared `let`): its body is a nested scope, and
                        // the application is multivalued when the body is.
                        if (collectNonDeterministicAtomsRecursively(f.body, f, f.body.id)) {
                            isMultivalued = true
                        }
                        // A `match` as the value of such an application — `(let $v (match …) B)` —
                        // binds `$v` once per result, as in the reference, so it is lifted here.
                        if (!barrierArg) atom.atoms.drop(1).forEach { arg ->
                            if (arg is Expression && (arg.atoms.firstOrNull() as? Symbol)?.name == "match") {
                                val scopeId = reducedScopeId ?: getScopeId(arg)
                                if (scopeId != arg.id) {
                                    multivaluedCalls[arg.id] = variableCount
                                    multivaluedCallsInverse.getOrPut(scopeId) { mutableListOf() }
                                        .add(variableCount to arg)
                                    variableCount++
                                    multivaluedAtoms.add(arg.id)
                                    isMultivalued = true
                                }
                            }
                        }
                    }

                    else -> {}
                }

                if (atom.isIfForm()) {
                    isMultivalued = isMultivalued or collectNonDeterministicAtomsRecursively(
                        atom.atoms[1],
                        functionDefinition,
                        atom.id
                    )
                    isMultivalued = isMultivalued or collectNonDeterministicAtomsRecursively(
                        atom.atoms[2],
                        functionDefinition,
                        atom.atoms[2].id
                    )
                    isMultivalued = isMultivalued or collectNonDeterministicAtomsRecursively(
                        atom.atoms[3],
                        functionDefinition,
                        atom.atoms[3].id
                    )
                } else {
                    // A function call scopes its multivalued children to itself, so the
                    // flat-map chain wraps the call.
                    val headName = (atom.atoms[0] as? Symbol)?.name
                    // A multivalued COMPOUND — `(And (prevents …) (makes …))` — is compound-lifted
                    // in rewriteExpression. Its leaf calls bubble to the parent scope, so a
                    // variable they bind (`$z`) is in scope for the enclosing call
                    // (`(ift … (stop $z))`). A compound that is a barrier argument stays
                    // self-contained, matching rewriteExpression.
                    val isMvCompound = !barrierArg && headName != null &&
                            isMultivaluedHead(headName, atom.atoms.size - 1) &&
                            atom.atoms.drop(1).any { arg ->
                                arg is Expression && arg.atoms.isNotEmpty() &&
                                        arg.atoms[0] is Symbol &&
                                        isMultivaluedHead((arg.atoms[0] as Symbol).name, arg.atoms.size - 1)
                            }
                    val childScope = if (isMvCompound) {
                        reducedScopeId
                    } else if (barrierArg) {
                        // A barrier argument produces its whole bag itself: a compound like
                        // `(+ (superpose (1 2 3)) 1)` must not lift past the barrier and wrap it.
                        atom.id
                    } else if (headName != null && userDefinition(headName) != null) {
                        atom.id
                    } else reducedScopeId

                    val childIsBarrierArg = (atom.atoms[0] as? Symbol)?.name in BARRIER_FUNCTIONS

                    // An inert-ATOM argument (`get-type`) stays raw in rewriteExpression, so
                    // nothing inside it may register a lift.
                    val headInertParams = headName
                        ?.let { context.resolve(it)?.jvmMethod?.inertAtomParams } ?: emptySet()

                    atom.atoms.drop(1).forEachIndexed { i, it ->
                        if (i in headInertParams) return@forEachIndexed
                        if (collectNonDeterministicAtomsRecursively(
                                it,
                                functionDefinition,
                                childScope,
                                childIsBarrierArg
                            )
                        ) isMultivalued = true
                    }
                }
            }

            is Lambda -> {
                // A lambda in argument position: its body is a nested scope, but the lambda
                // value itself is not a bag.
                collectNonDeterministicAtomsRecursively(atom.body, atom, atom.body.id)
                return false
            }

            else -> return false
        }
        if (isMultivalued) multivaluedAtoms.add(atom.id)
        return isMultivalued
    }

    private fun isScalarBarrierCall(atom: Expression): Boolean {
        val name = (atom.atoms[0] as? Symbol)?.name ?: return false
        return name in BARRIER_FUNCTIONS && !isMultivaluedHead(name, atom.atoms.size - 1)
    }

    private fun Expression.checkIsNonDeterministicRecursively(): Boolean {
        if (atoms.isEmpty()) return false
        // A Symbol head may be a data constructor or a builtin, absent from definedFunctions.
        val head = atoms[0]
        if (head is Symbol && calleeAt(head.name, atoms.size - 1)?.multivalued == true) return true
        atoms.drop(1).forEach {
            if (it is Expression && it.checkIsNonDeterministicRecursively()) return true
        }
        return false
    }

    /**
     * Whether [atom] evaluates to a result BAG rather than one value, i.e. whether the innermost
     * lift wrap must FLAT_MAP_ or may MAP_:
     *
     *  * a call to a multivalued user or system function (`get-type`, `superpose`, …);
     *  * an applied lambda (a `let`) whose body yields a bag — asked recursively, since only the
     *    innermost of a `let` chain may hold the call. The declared return type and the body's
     *    own type are consulted too, as rewriting rebuilds nodes under fresh ids that are not in
     *    `multivaluedAtoms`;
     *  * a `map?` / `flat-map?` node;
     *  * a reducible `=` form dispatched through JettaCallSite, whose bag size is known only at
     *    run time.
     */
    private fun yieldsBag(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.isEmpty()) return false
        return when (val h = atom.atoms[0]) {
            is Symbol -> isMultivaluedHead(h.name, atom.atoms.size - 1)
            is Lambda ->
                h.body.isNonDeterministic() || h.returnType is SeqType ||
                    h.body.type is SeqType || yieldsBag(h.body)
            is Special ->
                h.value == Predefined.PATTERN ||
                    h == PredefinedAtoms.MAP_ || h == PredefinedAtoms.FLAT_MAP_
            else -> false
        }
    }

    /**
     * Whether an application of [name] to [argumentCount] arguments answers a result BAG — a
     * multivalued user function or system function. `match` is excluded: it owns its result
     * scope and is never lifted.
     *
     * A name is this callee only at its own arity; at any other the form is data
     * (`Context.resolveAtom` leaves it inert), e.g. a two-argument `(map-atom (1 2 3) mapfun)`.
     */
    private fun isMultivaluedHead(name: String, argumentCount: Int): Boolean {
        if (name == "match") return false
        return calleeAt(name, argumentCount)?.multivalued
            ?: (context.resolve(name, argumentCount)?.isMultiValued == true)
    }

    /** [userDefinition], narrowed to a call that passes the number of arguments it declares. */
    private fun calleeAt(name: String, argumentCount: Int): Context.SymbolDef? =
        userDefinition(name)?.takeIf { it.arity == null || it.arity == argumentCount }

    /**
     * The user `=` definition a call to [name] actually reaches, or null when the call links to the
     * builtin instead — no rule at all, or a rule shadowed by a runtime function of the same name
     * (as `Context.resolve` prefers the builtin; e.g. the stdlib's `cdr-atom` rule).
     */
    private fun userDefinition(name: String): Context.SymbolDef? =
        context.definedFunctions[name]?.takeUnless { it.shadowedByRuntime }

    private fun getArrayTypeForFunc(op: Atom, name: String): ArrowType? =
        (userDefinition(name)?.arrowType?.types
            ?: context.resolve(name)?.arrowType?.types)?.let { types ->
            val returnType = types.last()
            // The lambda receives individual elements of a multivalued result.
            val elementType = if (returnType is SeqType) returnType.elementType else returnType
            ArrowType(
                elementType,
                if (op == PredefinedAtoms.FLAT_MAP_) SeqType(elementType) else elementType
            )
        }

    private fun mkVariable(i: Int, position: SourcePosition?): Variable =
        Variable("__var$i", position = position)

    private fun Atom.isNonDeterministic(): Boolean = multivaluedAtoms.contains(id)
}