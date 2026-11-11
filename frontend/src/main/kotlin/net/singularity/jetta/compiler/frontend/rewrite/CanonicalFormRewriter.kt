package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.SymbolDef
import net.singularity.jetta.compiler.frontend.resolve.getJvmClassName

/**
 * Lifts the multivalued calls of each function body into `map?` / `flat-map?` over their result
 * bags — an A-normal form in which a bag is bound to a variable before anything uses it.
 *
 * One rule does it ([norm]): a call that answers a bag is replaced by a fresh variable `$__varN`,
 * and the binding is added to the innermost enclosing [Scope]; a scope wraps its body in its
 * bindings, the first one outermost (left-to-right evaluation, as in the reference). The scopes are
 * where a bag may not escape: a function body, a lambda body, an `if` arm, the arguments of a call
 * to a user function, the argument of a non-determinism barrier (`collapse`), the head of a tuple.
 * A multivalued `if` below the root is first extracted into a function of its own.
 */
class CanonicalFormRewriter(
    private val context: Context,
) : Rewriter {

    private var variableCount = 0
    private var functionCount = 0
    private val functions = mutableListOf<FunctionDefinition>()

    override fun rewrite(source: ParsedSource): ParsedSource {
        source.code.forEach { functions.add(it as FunctionDefinition) }
        val result = mutableListOf<Atom>()
        // Indexed: a lifted `if` appends its function to [functions] while this loop runs.
        var i = 0
        while (i < functions.size) {
            val def = functions[i++]
            result.add(def.copy(body = rewriteFunction(source.getJvmClassName(), def), position = def.position))
        }
        functions.clear()
        return ParsedSource(source.filename, result)
    }

    private fun rewriteFunction(owner: String, functionDefinition: FunctionLike): Atom =
        if (functionDefinition is FunctionDefinition && functionDefinition.name != FunctionRewriter.MAIN) {
            when (val body = functionDefinition.body) {
                is Match -> {
                    Match(
                        branches = body.branches.map { branch ->
                            val rewritten = scoped(extractIfStatementsIfNeeded(owner, branch.body, root = true))
                            MatchBranch(branch.cond, rewritten, branch.destructuredBindings, branch.sourceOrdinal)
                        },
                        returnType = body.returnType,
                        position = body.position
                    )
                }
                else -> scoped(extractIfStatementsIfNeeded(owner, body, root = true))
            }
        } else functionDefinition.body

    /**
     * Lift every multivalued `if` below the root of [atom] into a function `__fN` of the
     * variables it uses, and call that instead.
     */
    private fun extractIfStatementsIfNeeded(owner: String, atom: Atom, root: Boolean): Atom {
        if (atom !is Expression || atom.atoms.isEmpty()) return atom
        if (root || !atom.isIfForm() || !atom.checkIsNonDeterministicRecursively()) {
            return Expression(
                atoms = atom.atoms.map { extractIfStatementsIfNeeded(owner, it, false) },
                type = atom.type,
                id = atom.id,
                resolved = atom.resolved,
                position = atom.position
            )
        }
        val functionName = "__f${functionCount++}"
        val params = variablesOf(atom)
        // A captured variable, or the lifted `if` itself, may have no inferred type; it is then
        // `Atom`, the dynamic top type, passed as a reference.
        val arrowType = ArrowType(params.map { it.type ?: GroundedType.ATOM } + (atom.type ?: GroundedType.ATOM))
        val def = FunctionDefinition(
            functionName, params, arrowType, atom, annotations = mutableListOf(PredefinedAtoms.MULTIVALUED),
        )
        functions.add(def)
        context.resolveFunctionDefinition(owner, def)
        val call = Expression(Symbol(functionName), *params.toTypedArray(), position = atom.position)
        call.resolved = context.resolve(functionName)
        return call
    }

    /** The variables of [atom] by name, in first-occurrence order; the last occurrence's node wins. */
    private fun variablesOf(atom: Atom): List<Variable> {
        val variables = mutableMapOf<String, Variable>()
        fun walk(a: Atom) {
            when (a) {
                is Variable -> variables[a.name] = a
                is Expression -> a.atoms.forEach(::walk)
                else -> {}
            }
        }
        walk(atom)
        return variables.values.toList()
    }

    private fun Atom.isIf(): Boolean = (this is Special && this.value == Predefined.IF)

    /**
     * A complete `if` — condition and both arms. A partially applied one (`(if $c)`) is data;
     * see [isMisappliedSpecial].
     */
    private fun Expression.isIfForm(): Boolean = atoms[0].isIf() && !isMisappliedSpecial()

    /** Where the bindings of the bags met below [root] are wrapped; see the class comment. */
    private class Scope(val root: Atom, val bindRoot: Boolean = true) {
        val binds = mutableListOf<Pair<Int, Atom>>()
    }

    /**
     * [body] as a scope of its own: normalized, then wrapped in the bindings it collected.
     * [bindRoot]: a user multivalued call that is the whole body is bound too (match-branch
     * destructuring depends on it) — not in a lambda value, whose body answers the bag as it is.
     */
    private fun scoped(body: Atom, bindRoot: Boolean = true): Atom {
        val scope = Scope(body, bindRoot)
        return wrap(norm(body, scope), scope)
    }

    /**
     * [body] inside the bindings of [scope], the first binding outermost. The innermost wrap
     * flat-maps when [body] itself answers a bag and maps when it answers one value; every outer
     * one flat-maps, giving the cartesian product: `(pair (bin) (bin))` → `((A A) (A B) (B A) (B B))`.
     */
    private fun wrap(body: Atom, scope: Scope): Atom {
        var result = body
        var op = if (yieldsBag(body)) PredefinedAtoms.FLAT_MAP_ else PredefinedAtoms.MAP_
        for ((v, source) in scope.binds.asReversed()) {
            val type = (source as? Expression)?.takeIf { it.atoms.firstOrNull() is Symbol }?.let { callLambdaType(op, it) }
                ?: liftLambdaType(op, source.type)
            result = lift(op, v, type, result, source, scope.root.position)
            op = PredefinedAtoms.FLAT_MAP_
        }
        return result
    }

    /** Binds [source] in [scope] and answers the variable standing for each of its results. */
    private fun bind(scope: Scope, source: Atom, position: SourcePosition?): Variable {
        val v = variableCount++
        scope.binds.add(v to source)
        return mkVariable(v, position)
    }

    /**
     * [atom] in A-normal form: each bag it holds outside a boundary bound in [scope] (or in a
     * scope [atom] opens). [barrierArg]: [atom] is an argument of a non-determinism barrier, which
     * consumes its whole bag, so it is a scope of its own and is never bound itself.
     */
    private fun norm(atom: Atom, scope: Scope, barrierArg: Boolean = false): Atom = when (atom) {
        // A lambda in argument position is a value; its body is a scope.
        is Lambda -> normLambda(atom, bindRoot = false)
        is Expression -> when {
            atom.atoms.isEmpty() || atom.atoms[0].isQuoteHead() -> atom
            atom.isIfForm() -> normIf(atom, scope)
            // The match template is evaluated per result; nothing inside is lifted.
            atom.headName() == "match" && atom.atoms[0] is Symbol -> atom
            else -> normApplication(atom, scope, barrierArg)
        }
        else -> atom
    }

    private fun normLambda(lambda: Lambda, bindRoot: Boolean): Lambda =
        scoped(lambda.body, bindRoot).let { if (it === lambda.body) lambda else lambda.copy(body = it) }

    private fun normApplication(e: Expression, scope: Scope, barrierArg: Boolean): Atom {
        val head = e.atoms[0]
        val headName = e.headName()
        val argumentCount = e.atoms.size - 1
        val multivalued = head is Symbol && isMultivaluedHead(head.name, argumentCount)
        val directBagArgs = e.atoms.drop(1).any(::isMultivaluedCall)
        // A node that is the root of [scope] shares it.
        val own = if (scope.root === e) scope else Scope(e)
        // Where the arguments' bags are bound. A multivalued COMPOUND — `(And (prevents …)
        // (makes …))` — passes them to the enclosing scope, so a variable they bind (`$z`) is in
        // scope for the enclosing call (`(ift … (stop $z))`). A barrier argument and a call to a
        // user function bind them themselves.
        val argScope = when {
            !barrierArg && multivalued && directBagArgs -> scope
            barrierArg -> own
            head is Symbol && headName != null && userDefinition(headName) != null -> own
            else -> scope
        }
        // A lift already in place (`map?` / `flat-map?`, from an earlier lowering) consumes its
        // source bag as a barrier does.
        val lifted = head == PredefinedAtoms.MAP_ || head == PredefinedAtoms.FLAT_MAP_
        val barrierHead = headName in Predefined.BARRIER_FUNCTIONS || lifted
        // An inert-ATOM parameter (`get-type`) takes the unreduced term: never lifted.
        val inert = context.inertParamsOf(headName)
        // Arguments that answer a bag without being a bound call themselves — a multivalued call
        // over bags, a scalar user call wrapping its own lifts (`(s-tv (TV $a))`) — are bound here,
        // innermost, where the bags they bind into this node's scope are in scope.
        val compounds = mutableListOf<Pair<Int, Atom>>()

        fun argument(a: Atom, scopeOfA: Scope): Atom {
            val r = norm(a, scopeOfA, barrierHead)
            if (a is Expression && r is Variable) return Variable(r.name, position = e.position)
            if (!barrierHead && a is Expression && a.atoms.isNotEmpty() &&
                (a.atoms[0] is Symbol || a.atoms[0] is Lambda) &&
                // A scalar barrier (`collapse`) answers one value, a bag-answering one (`unique`) a bag.
                !isScalarBarrierCall(a) && yieldsBag(r)
            ) {
                val v = variableCount++
                compounds.add(v to r)
                return mkVariable(v, e.position)
            }
            return r
        }

        val atoms = e.atoms.mapIndexed { i, a ->
            when {
                i == 0 -> when (a) {
                    // An applied lambda — a desugared `let`.
                    is Lambda -> normLambda(a, bindRoot = true)
                    // A tuple's application head (`((let …) …)`) binds its bags at the tuple.
                    is Expression -> argument(a, own)
                    else -> a
                }
                (i - 1) in inert -> a
                // A `match` as the value of an applied lambda — `(let $v (match …) B)` — binds `$v`
                // once per result, as in the reference.
                head is Lambda && !barrierArg && a is Expression && a.headName() == "match" &&
                    a.atoms[0] is Symbol && scope.root !== a -> bind(scope, a, e.position)
                else -> argument(a, argScope)
            }
        }
        val changed = atoms.indices.any { atoms[it] !== e.atoms[it] }

        if (multivalued && !directBagArgs && !barrierArg) {
            val call = if (changed) e.copy(atoms = atoms) else e
            if (own === scope) {
                // At the root of its scope. A system multivalued call answers its bag directly.
                // A user one is bound too — match-branch destructuring depends on the binding —
                // unless bags of its own arguments are bound around it: then it is the body.
                if (!scope.bindRoot || calleeAt(headName!!, argumentCount) == null || scope.binds.isNotEmpty()) return call
                return bind(scope, call, e.position)
            }
            // A user call opened its own scope for its arguments' bags.
            return bind(scope, if (own.binds.isEmpty()) call else wrap(call, own), e.position)
        }

        if (!changed && compounds.isEmpty() && own.binds.isEmpty()) return e
        var result: Atom = Expression(atoms = atoms, position = e.position)
        var op = if (yieldsBag(result)) PredefinedAtoms.FLAT_MAP_ else PredefinedAtoms.MAP_
        for ((v, source) in compounds) {
            result = lift(op, v, liftLambdaType(op, source.type), result, source, e.position)
            op = PredefinedAtoms.FLAT_MAP_
        }
        return if (own === scope) result else wrap(result, own)
    }

    /** `(OP (\ $__varV BODY) SOURCE)`: [body] applied to each element of [source]'s bag. */
    private fun lift(op: Atom, v: Int, lambdaType: ArrowType?, body: Atom, source: Atom, position: SourcePosition?): Expression =
        Expression(op, Lambda(listOf(mkVariable(v, position)), lambdaType, body, position = position), source, position = position)

    // Lambda type for a lift: it takes one element of the bag and returns a bag (FLAT_MAP_) or
    // one element (MAP_). Provisional — re-resolution re-types the lambda from its body.
    private fun liftLambdaType(op: Atom, type: Atom?): ArrowType {
        val t = type ?: GroundedType.ATOM
        val elementType = if (t is SeqType) t.elementType else t
        return ArrowType(elementType, if (op == PredefinedAtoms.FLAT_MAP_) SeqType(elementType) else elementType)
    }

    /**
     * `(if C T E)`: the bags of `C` are bound around the whole `if`, each arm is a scope. When one
     * arm answers a bag the other is seq-wrapped, since a multivalued `-> T` function is physically
     * `List<T>`: `(if (== …) $v (lookup … $rest))`.
     */
    private fun normIf(e: Expression, scope: Scope): Atom {
        val own = if (scope.root === e) scope else Scope(e)
        val cond = norm(e.atoms[1], own)
        val arms = listOf(scoped(e.atoms[2]), scoped(e.atoms[3]))
        val bags = arms.map(::yieldsBag)
        if (bags.none { it } && cond === e.atoms[1] && own.binds.isEmpty()) return e
        val homogenized = arms.mapIndexed { i, arm ->
            // An arm typed SeqType (a tail `(empty)`) is already a List.
            if (!bags[i] && e.atoms[i + 2].type !is SeqType && bags[1 - i])
                Expression(Special(Predefined.SEQ), arm, type = SeqType(arm.type ?: GroundedType.ATOM))
            else arm
        }
        val type = if (bags.any { it }) {
            (homogenized[0].type as? SeqType) ?: (homogenized[1].type as? SeqType) ?: SeqType(e.type ?: GroundedType.ATOM)
        } else e.type
        val result = Expression(atoms = listOf(e.atoms[0], cond) + homogenized, type = type, id = e.id)
        return if (own === scope) result else wrap(result, own)
    }

    /** A Symbol-headed application of a multivalued function at its own arity; see [isMultivaluedHead]. */
    private fun isMultivaluedCall(atom: Atom): Boolean {
        val head = (atom as? Expression)?.atoms?.firstOrNull() as? Symbol ?: return false
        return isMultivaluedHead(head.name, atom.atoms.size - 1)
    }

    private fun isScalarBarrierCall(atom: Expression): Boolean {
        val name = atom.headName() ?: return false
        return name in Predefined.BARRIER_FUNCTIONS && !isMultivaluedHead(name, atom.atoms.size - 1)
    }

    private fun Expression.checkIsNonDeterministicRecursively(): Boolean {
        if (atoms.isEmpty()) return false
        // A Symbol head may be a data constructor or a builtin, absent from definedFunctions.
        val head = atoms[0]
        if (head is Symbol && calleeAt(head.name, atoms.size - 1) != null && isMultivaluedHead(head.name, atoms.size - 1)) return true
        atoms.drop(1).forEach {
            if (it is Expression && it.checkIsNonDeterministicRecursively()) return true
        }
        return false
    }

    /**
     * Whether the normalized [atom] evaluates to a result BAG rather than one value, i.e. whether
     * a wrap around it must FLAT_MAP_ or may MAP_:
     *
     *  * a call to a multivalued user or system function (`get-type`, `superpose`, …);
     *  * an applied lambda (a `let`) whose body yields a bag;
     *  * a `map?` / `flat-map?` / `seq` node, or an `if` with such an arm;
     *  * a reducible `=` form dispatched through JettaCallSite, whose bag size is known only at
     *    run time.
     */
    private fun yieldsBag(atom: Atom): Boolean {
        if (atom !is Expression || atom.atoms.isEmpty()) return false
        if (atom.isIfForm()) return atom.type is SeqType || yieldsBag(atom.atoms[2]) || yieldsBag(atom.atoms[3])
        return when (val h = atom.atoms[0]) {
            is Symbol -> isMultivaluedCall(atom)
            is Lambda -> h.returnType is SeqType || h.body.type is SeqType || yieldsBag(h.body)
            is Special ->
                h.value == Predefined.PATTERN || h.value == Predefined.SEQ ||
                    h == PredefinedAtoms.MAP_ || h == PredefinedAtoms.FLAT_MAP_
            else -> false
        }
    }

    /**
     * Whether an application of [name] to [argumentCount] arguments answers a result BAG
     * ([Context.isMultivaluedApplication]). `match` is excluded: it owns its result scope and is
     * never lifted.
     */
    private fun isMultivaluedHead(name: String, argumentCount: Int): Boolean =
        name != "match" && context.isMultivaluedApplication(name, argumentCount)

    /** [userDefinition], narrowed to a call that passes the number of arguments it declares. */
    private fun calleeAt(name: String, argumentCount: Int): SymbolDef? =
        userDefinition(name)?.takeIf { it.arity == null || it.arity == argumentCount }

    /**
     * The user `=` definition a call to [name] actually reaches, or null when the call links to the
     * builtin instead — no rule at all, or a rule shadowed by a runtime function of the same name
     * (as `Context.resolve` prefers the builtin; e.g. the stdlib's `cdr-atom` rule).
     */
    private fun userDefinition(name: String): SymbolDef? =
        context.definedFunctions[name]?.takeUnless { it.shadowedByRuntime }

    /** [liftLambdaType] over the declared result of [call]'s head; null when it has no signature. */
    private fun callLambdaType(op: Atom, call: Expression): ArrowType? {
        val name = (call.atoms[0] as Symbol).name
        val types = userDefinition(name)?.arrowType?.types ?: context.resolve(name)?.arrowType?.types
        return types?.let { liftLambdaType(op, it.last()) }
    }

    private fun mkVariable(i: Int, position: SourcePosition?): Variable =
        Variable("__var$i", position = position)

}
