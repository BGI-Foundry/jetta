package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter
import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.messages.CannotInferTypeMessage
import net.singularity.jetta.compiler.frontend.resolve.messages.CannotResolveSymbolMessage
import net.singularity.jetta.compiler.frontend.resolve.messages.IncompatibleTypesMessage
import net.singularity.jetta.compiler.frontend.resolve.messages.ShadowedByBuiltinMessage
import net.singularity.jetta.compiler.frontend.rewrite.CanonicalFormRewriter
import net.singularity.jetta.compiler.frontend.rewrite.CompositeRewriter
import net.singularity.jetta.compiler.frontend.rewrite.LowerAssertExpressionsRewriter
import net.singularity.jetta.compiler.frontend.rewrite.MarkMultivaluedFunctionsRewriter
import net.singularity.jetta.compiler.frontend.rewrite.QuotePureSymbolicBodiesRewriter
import net.singularity.jetta.compiler.frontend.rewrite.ReplaceNodesRewriter
import net.singularity.jetta.runtime.space.Space
import net.singularity.jetta.compiler.logger.Logger
import kotlin.collections.component1
import kotlin.collections.component2

class Context private constructor(
    private val messageCollector: MessageCollector,
    private val mapImpl: JvmMethod?,
    private val flatMapImpl: JvmMethod?,
    private val space: Space,
    // Durable symbol tables — the resolved output of AOT, shared copy-on-write by [fork].
    val definedFunctions: MutableMap<String, SymbolDef>,
    private val resolvedFunctions: MutableMap<String, SymbolDef>,
    private val functions: MutableMap<String, FunctionDefinition>,
    private val systemFunctions: MutableMap<String, ResolvedSymbol>,
    private val functionOwners: MutableMap<String, List<SymbolDef>>,
) {
    constructor(
        messageCollector: MessageCollector,
        mapImpl: JvmMethod? = null,
        flatMapImpl: JvmMethod? = null,
        space: Space,
    ) : this(
        messageCollector, mapImpl, flatMapImpl, space,
        mutableMapOf(), mutableMapOf(), mutableMapOf(), mutableMapOf(), mutableMapOf(),
    )

    private val logger = Logger.getLogger(Context::class.java)

    /** System function whose argument is a data tuple to enumerate (operator-as-data boundary). */
    private val SUPERPOSE = "superpose"
    // Transient working state of a resolve pass; never shared by [fork].
    private val unresolvedElements = mutableMapOf<Int, AtomWithTypeInfo>()
    private val nodesToReplace = mutableMapOf<Atom, Atom>()
    private var main: FunctionDefinition? = null
    private val mapSymbol = mapImpl?.let { ResolvedSymbol(it, null, false) }
    private val flatMapSymbol = flatMapImpl?.let { ResolvedSymbol(it, null, false) }
    private val matchPatterns = mutableSetOf<Expression>()

    /**
     * Fork this resolved environment for JIT-eval. The durable symbol tables are shared
     * copy-on-write via [OverlayMap], so the fork's `__evalN` never reaches the AOT tables.
     * [forkSpace] must be a throwaway space — FunctionRewriter writes the synthetic
     * `(= (__evalN) …)` rule into it — and [forkMessageCollector] isolates eval diagnostics.
     *
     * Eval'd code calling a user function links against the already-compiled class.
     */
    fun fork(forkSpace: Space, forkMessageCollector: MessageCollector): Context = Context(
        forkMessageCollector,
        mapImpl,
        flatMapImpl,
        forkSpace,
        OverlayMap(definedFunctions),
        OverlayMap(resolvedFunctions),
        OverlayMap(functions),
        OverlayMap(systemFunctions),
        OverlayMap(functionOwners),
    )

    fun getSpace(): Space {
        if (matchPatterns.isNotEmpty()) {
            space.mkIndex(matchPatterns.distinct())
            matchPatterns.clear()
        }
        return space
    }

    private fun cleanUp() {
        unresolvedElements.clear()
    }

    fun clearMessages() {
        messageCollector.clear()
    }

    /**
     * A function this context can resolve a call to: either compiled here ([func] is its
     * definition) or linked from a compiled module's `.jctx` interface ([linked] is that entry and
     * [func] is null — there is no body to analyse).
     *
     * Call sites read it through the accessors below rather than off [func].
     */
    data class SymbolDef(
        val owner: String,
        val func: FunctionDefinition?,
        val linked: ModuleInterfaceEntry? = null,
    ) {
        val name: String get() = func?.name ?: linked!!.name

        /** The declared MeTTa type — refined in place for a source function, final for a linked one. */
        val arrowType: ArrowType? get() = func?.arrowType ?: linked?.declaredType

        val multivalued: Boolean get() = func?.isMultivalued() ?: (linked?.multivalued == true)

        /** A source rule the resolver will not link a call to, because a builtin serves that name
         *  and arity. Never true for a linked entry: its module already dropped those. */
        val shadowedByRuntime: Boolean get() = func?.isShadowedByRuntime() == true

        /** The JVM descriptor, or null for a function that never got an arrow type. */
        val descriptor: String?
            get() = linked?.descriptor ?: func?.takeIf { it.arrowType != null }?.getJvmDescriptor()

        /** How many arguments a call must pass, or null when the type is unknown. */
        val arity: Int? get() = arrowType?.let { it.types.size - 1 }

        /**
         * The parameter variables for eta-expanding this function's name into `(\ params (f params))`.
         * A linked function gets fresh binders synthesized from its arity.
         */
        fun parameterVariables(): List<Variable> =
            func?.params ?: List(arity ?: 0) { Variable("p$it") }
    }

    /**
     * The module interface for everything resolved in this context, serialized to `<program>.jctx`.
     * Two readers: the runtime (`JettaLinkRegistry`) reads the first four columns to link
     * `($f x)` to a compiled method, and the compiler reads whole entries when it imports an
     * already-compiled module — see [ModuleInterfaceEntry].
     *
     * Context-global (owner disambiguates). Skips synthetic entries (`__eval*`, `__main*`),
     * `main`, functions without an arrow type, and definitions shadowed by a builtin (codegen
     * emits no method for them).
     */
    fun linkerTable(): List<ModuleInterfaceEntry> =
        resolvedFunctions.entries
            .filter { (name, def) ->
                !name.startsWith("__") && name != "main" && def.arrowType != null &&
                        !def.shadowedByRuntime
            }
            .map { (name, def) ->
                // A linked entry passes through unchanged.
                def.linked?.let { return@map it }
                val jvm = def.toJvm()
                ModuleInterfaceEntry(
                    name = name,
                    owner = def.owner,
                    descriptor = jvm.descriptor,
                    multivalued = def.multivalued,
                    signature = jvm.signature,
                    declaredType = def.arrowType,
                    inertAtomParams = jvm.inertAtomParams,
                    templateAtomParams = jvm.templateAtomParams,
                )
            }

    private data class AtomWithTypeInfo(val atom: Atom, val info: Scope)

    private data class Scope(
        val functionDefinition: FunctionLike,
        val parent: Scope? = null
    ) {
        val isProvided = functionDefinition.arrowType != null
        val data = mutableMapOf<String, Atom?>()

        init {
            val arrowType = functionDefinition.arrowType
            if (arrowType != null) {
                data.putAll(functionDefinition.params.map { it.name }
                    .zip(arrowType.types.dropLast(1)).toMap())
            } else {
                functionDefinition.params.forEach {
                    data[it.name] = null
                }
            }
        }

        fun join(child: FunctionLike): Scope = Scope(child, parent = this)

        operator fun get(variableName: String): Pair<FunctionLike, Atom?>? {
            if (data.containsKey(variableName)) return functionDefinition to data[variableName]
            if (parent == null) return null
            return parent[variableName]
        }
    }

    private fun SymbolDef.toJvm(): JvmMethod {
        // A linked entry already carries the result of the body analysis below.
        linked?.let { return it.toJvmMethod() }
        val func = func!!
        // A parameter declared literally `Atom` (hyperon's meta-type) is held unreduced (inert)
        // when it never reaches the result — consumed by clause guards alone, as in
        // `(= (eqa $x $x) T)`. If it does reach the result, it is only a template param: hyperon
        // would re-reduce the returned term, but JeTTa returns results as they stand, so a held
        // `(add-atom &kb (Green $x))` would never perform its write. Decided per parameter.
        val declared = func.declaredAtomParams
        val escaping = if (declared.isEmpty()) emptySet() else resultVariableNames(func.body)
        val destructured = if (declared.isEmpty()) emptySet() else destructuredParamIndices(func.body)
        val held = declared.filterTo(mutableSetOf()) {
            func.params.getOrNull(it)?.name !in escaping && it !in destructured
        }
        // A parameter whose value uses are already wrapped in `(__force …)` is always held.
        held += func.heldAtomParams
        return JvmMethod(
            owner = owner,
            name = func.name,
            descriptor = func.getJvmDescriptor(),
            signature = func.getSignature(),
            inertAtomParams = held,
            templateAtomParams = declared - held,
        )
    }

    /**
     * The variable names that can appear in what [atom] evaluates to. A `Match` branch's `cond`
     * is a guard, so only branch bodies are followed. A `Lambda` conservatively reports all of
     * its variables.
     */
    private fun resultVariableNames(atom: Atom): Set<String> = when (atom) {
        is Variable -> setOf(atom.name)
        is Match -> atom.branches.flatMapTo(mutableSetOf()) { resultVariableNames(it.body) }
        is Expression -> atom.atoms.flatMapTo(mutableSetOf()) { resultVariableNames(it) }
        is Lambda -> allVariableNames(atom.body)
        else -> emptySet()
    }

    /**
     * Indices of the parameters some clause takes apart. Such a parameter escapes to the result
     * through its pieces, not by name — `(= (ev (Plus $a $b)) (+ (ev $a) (ev $b)))` binds
     * `$a <- $var0[1]` — so [resultVariableNames] alone would miss it.
     */
    private fun destructuredParamIndices(atom: Atom): Set<Int> = when (atom) {
        is Match -> atom.branches.flatMapTo(mutableSetOf()) { branch ->
            branch.destructuredBindings.map { it.paramIndex } + destructuredParamIndices(branch.body)
        }
        is Expression -> atom.atoms.flatMapTo(mutableSetOf()) { destructuredParamIndices(it) }
        is Lambda -> destructuredParamIndices(atom.body)
        else -> emptySet()
    }

    /** Every variable name anywhere in [atom], guards included. */
    private fun allVariableNames(atom: Atom): Set<String> = when (atom) {
        is Variable -> setOf(atom.name)
        is Match -> atom.branches.flatMapTo(mutableSetOf()) {
            allVariableNames(it.body) + (it.cond?.let(::allVariableNames) ?: emptySet())
        }
        is Expression -> atom.atoms.flatMapTo(mutableSetOf()) { allVariableNames(it) }
        is Lambda -> allVariableNames(atom.body)
        else -> emptySet()
    }

    /**
     * Record [owner] among ALL the modules that define [func]'s name, beside the single-owner
     * `resolvedFunctions` (whose last writer wins). Keyed by owner, so the repeated resolution
     * rounds over one source refresh that module's entry instead of appending to it.
     */
    private fun recordFunctionOwner(def: SymbolDef) {
        val current = functionOwners[def.name].orEmpty()
        functionOwners[def.name] = current.filterNot { it.owner == def.owner } + def
    }

    private fun addResolvedFunction(owner: String, func: FunctionDefinition) {
        logger.debug { "Registered function: ${func.name} :: ${func.arrowType ?: "untyped"} (owner=$owner)" }
        val def = SymbolDef(owner, func)
        resolvedFunctions[func.name] = def
        recordFunctionOwner(def)
        main?.let {
            val lastCall = when (it.body) {
                is Expression -> (it.body as Expression).atoms.last()
                else -> it.body
            }
            if (lastCall is Expression &&
                (lastCall.atoms[0] as? Symbol)?.name == func.name
            ) {
                it.arrowType = if (func.isMultivalued()) {
                    it.annotations.add(PredefinedAtoms.MULTIVALUED)
                    ArrowType(listOf(SeqType(func.returnType!!)))
                } else {
                    ArrowType(listOf(func.returnType!!))
                }
                lastCall.resolved = resolve(func.name)
            }
        }
    }

    fun addExternalFunctions(source: ParsedSource) {
        val external =
            source.code.filter { it is FunctionDefinition && it.annotations.contains(PredefinedAtoms.EXPORT) }
                .map { it as FunctionDefinition }
        external.forEach {
            val def = SymbolDef(source.getJvmClassName(), it)
            resolvedFunctions[it.name] = def
            recordFunctionOwner(def)
        }
    }

    /**
     * Register a previously compiled module from its `.jctx` interface: calls link against the
     * classes the entries name, without touching the module's source.
     *
     * The entries land in the same tables as source functions, so resolution, the multi-owner
     * union ([visibleAlternativeOwners]), the multivalued lift and the linker table treat them alike.
     */
    fun addLinkedModule(entries: List<ModuleInterfaceEntry>) {
        entries.forEach { entry ->
            val def = SymbolDef(entry.owner, func = null, linked = entry)
            logger.debug { "Linked function: ${entry.name} :: ${entry.declaredType ?: "untyped"} (owner=${entry.owner})" }
            resolvedFunctions[entry.name] = def
            definedFunctions[entry.name] = def
            recordFunctionOwner(def)
        }
    }

    /** Grounded operators the runtime links by symbol — `GroundedOps.OPS` / `UNARY_OPS`. */
    private val BUILTIN_OPERATOR_NAMES = setOf(
        "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "and", "or", "not",
    )

    /** A name the runtime serves: a registered builtin, or a grounded operator spelled as a Special. */
    private fun isBuiltinName(name: String): Boolean =
        systemFunctions.containsKey(name) || name in BUILTIN_OPERATOR_NAMES

    /** Whether [name] is a registered builtin — not a user function this context resolves. */
    fun isSystemFunction(name: String): Boolean = systemFunctions.containsKey(name)

    fun addSystemFunction(resolvedSymbol: ResolvedSymbol) {
        systemFunctions[resolvedSymbol.jvmMethod.name] = resolvedSymbol
    }

    private fun inferType(atom: Atom, scope: Scope, suggestedType: Atom? = null) {
        logger.trace { "Infer type for atom $atom" }
        when (atom) {
            is Expression -> inferTypeForExpression(atom, scope)
            is Variable -> {
                scope.data[atom.name]?.let {
                    atom.type = it
                }
            }

            is Grounded<*> -> {
                if (atom.type == null) atom.type = when (atom.value) {
                    is Int -> GroundedType.INT
                    is Double -> GroundedType.DOUBLE
                    is Boolean -> GroundedType.BOOLEAN
                    else -> GroundedType.ATOM
                }
            }

            is Symbol -> {
                // Plain symbol constants (e.g., T, F) — type is Atom
                atom.type = atom.type ?: GroundedType.ATOM
            }

            else -> TODO("atom=$atom")
        }
    }

    private fun inferTypeForExpression(expression: Expression, scope: Scope) {
        logger.trace { "Infer type for expression: $expression" }
        if (expression.atoms.isEmpty()) {
            expression.type = GroundedType.ATOM
            return
        }
        when (val atom = expression.atoms[0]) {
            is Symbol -> {
                val functionName = atom.name
                val resolvedSymbol = resolve(functionName)
                if (resolvedSymbol != null) {
                    expression.arguments().zip(resolvedSymbol.paramTypes())
                        .forEach { (arg, type) ->
                            when (arg) {
                                is Variable -> {
                                    // TODO: check previous value
                                    scope.data[arg.name] = type
                                }

                                is Grounded<*> -> {
                                    // A mismatched literal is left for the resolve pass to
                                    // box or report.
                                }

                                is Expression -> inferTypeForExpression(arg, scope)

                                is Lambda -> {
                                    // FIXME: do nothing for now
                                }

                                is Symbol -> {
                                    // FIXME: do nothing for now
                                }

                                // An operator passed as data — `(cons-atom + (1 2))` in a body:
                                // the symbol has no type to infer here.
                                is Special -> {}

                                else -> TODO("it=$arg")
                            }
                        }
                    expression.type = resolvedSymbol.arrowType().types.last()
                } else {
                    if (definedFunctions[functionName] == null) {
                        messageCollector.add(CannotResolveSymbolMessage(functionName, expression.position))
                        throw UndefinedSymbolException(functionName)
                    }
                }
            }

            is Special -> when (atom.value) {
                Predefined.IF -> {
                    val (_, cond, thenBranch, elseBranch) = expression.atoms
                    inferType(cond, scope)
                    inferType(thenBranch, scope)
                    inferType(elseBranch, scope, thenBranch.type)
                    inferType(thenBranch, scope, elseBranch.type)
                    // TODO: check types of then and else
                    // TODO: for simplicity now (should be unified)
                    expression.type = thenBranch.type ?: elseBranch.type
                }

                Predefined.COND_EQ,
                Predefined.COND_NEQ,
                Predefined.COND_LT,
                Predefined.COND_GT,
                Predefined.COND_LE,
                Predefined.COND_GE -> {
                    val (_, lhs, rhs) = expression.atoms
                    inferType(lhs, scope)
                    inferType(rhs, scope)
                    // Propagate a known side's type to an unknown side: `(== $v 5)` infers
                    // `$v: Int`.
                    if (lhs.type != null && rhs.type == null) {
                        rhs.type = lhs.type
                        if (rhs is Variable) scope.data[rhs.name] = lhs.type!!
                    }
                    if (lhs.type == null && rhs.type != null) {
                        lhs.type = rhs.type
                        if (lhs is Variable) scope.data[lhs.name] = rhs.type!!
                    }
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.TIMES, Predefined.MINUS, Predefined.PLUS,
                Predefined.DIVIDE, Predefined.DIV, Predefined.MOD -> {
                    val operands = expression.arguments()
                    operands.forEach { inferType(it, scope) }
                    inferArithmeticOperandTypes(atom.value, operands, scope)
                }

                Predefined.RUN_SEQ, Predefined.SEQ -> {
                    expression.arguments().forEach { inferType(it, scope) }
                    expression.type = expression.atoms.lastOrNull()?.type ?: GroundedType.ATOM
                }

                Predefined.MAP_, Predefined.FLAT_MAP_ -> { /* skip it */
                }

                Predefined.AND, Predefined.OR, Predefined.XOR, Predefined.NOT -> {
                    expression.arguments().forEach {
                        inferType(it, scope)
                    }
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.QUOTE -> {
                    expression.type = GroundedType.ATOM
                }

                else -> TODO("atom=$atom")
            }

            is Lambda -> {
                // Inline lambda application `((\ params body) args)`, e.g. a desugared `let`.
                expression.atoms.drop(1).forEach { inferType(it, scope) }
                expression.type = atom.returnType ?: GroundedType.ATOM
            }

            is Expression -> {
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Grounded<*> -> {
                // A literal-headed expression — `(1 2 $d)` — is a data tuple, typed ATOM; its
                // elements still need types for nested calls.
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Variable -> {
                // Variable-headed application `($f x y)`: typed by the variable's ArrowType if
                // any, otherwise ATOM; dispatched at run time by `JettaCallSite`.
                expression.atoms.drop(1).forEach { inferType(it, scope) }
                val arrow = atom.type as? ArrowType
                expression.type = arrow?.types?.lastOrNull() ?: GroundedType.ATOM
            }

            else -> TODO("atom=$atom")
        }
    }

    fun resolve(source: ParsedSource): ParsedSource {
        cleanUp()
        return resolveRecursively(source)
    }


    fun typeInferenceLoop(source: ParsedSource) {
        val postponedFunctions = mutableMapOf<String, Scope>()
        val owner = source.getJvmClassName()
        var iteration = 0
        try {
            do {
                iteration++
                val numElements = unresolvedElements.size
                logger.debug { "Type inference iteration $iteration: $numElements unresolved elements" }
                unresolvedElements.forEach { (id, data) ->
                    inferType(data.atom, data.info)
                    logger.debug { "  [$id] atom=${data.atom}, scope=${data.info}" }
                }
                unresolvedElements
                    .toList()
                    .map { (_, data) -> data.info }
                    .toSet()
                    .forEach {
                        if (it.functionDefinition is FunctionDefinition) {
                            if (!updateFunction(owner, it)) {
                                postponedFunctions[it.functionDefinition.name] = it
                            }
                        }
                    }
                val resolved = mutableListOf<Pair<Int, Atom>>()
                HashMap(unresolvedElements).forEach { (id, data) ->
                    resolveAtom(data.atom, data.info)
                    if (data.atom.type != null) {
                        logger.debug { "  Resolved [$id] ${data.atom} -> type=${data.atom.type}" }
                        resolved.add(id to data.atom)
                    }
                }
                resolved.forEach { unresolvedElements.remove(it.first) }
                logger.debug { "  Resolved ${resolved.size} elements, ${unresolvedElements.size} remaining" }
                val updated = mutableListOf<String>()
                postponedFunctions.forEach { (name, info) ->
                    if (updateFunction(owner, info)) {
                        logger.debug { "  Updated postponed function: $name :: ${info.functionDefinition.arrowType}" }
                        updated.add(name)
                    }
                }
                updated.forEach { postponedFunctions.remove(it) }
            } while (unresolvedElements.isNotEmpty() && unresolvedElements.size != numElements)
        } catch (_: UndefinedSymbolException) {
        }
        if (unresolvedElements.isNotEmpty()) {
            unresolvedElements.forEach { (_, data) ->
                if (data.info.functionDefinition is FunctionDefinition) {
                    messageCollector.add(
                        CannotInferTypeMessage(
                            data.atom,
                            data.info.functionDefinition
                        )
                    )
                }
            }
        }
    }

    private fun refineFunctionArrowTypes(): Boolean {
        var changed = false
        resolvedFunctions.toList().forEach { (_, def) ->
            // A linked function's type is final.
            val func = def.func ?: return@forEach
            val arrowType = func.arrowType ?: return@forEach
            val paramTypes = arrowType.types.dropLast(1)
            val currentReturn = arrowType.types.last()

            // 1. Lift ATOM parameters to a concrete type collected from the body
            //    (e.g. `$n` typed Int by a comparison or an arithmetic operand).
            val refinedParams = if (paramTypes.any { it == GroundedType.ATOM }) {
                val inferredParamTypes = mutableMapOf<String, Atom>()
                collectVariableTypes(func.body, inferredParamTypes)
                func.params.mapIndexed { index, param ->
                    if (paramTypes[index] == GroundedType.ATOM) {
                        val inferred = inferredParamTypes[param.name]
                        if (inferred != null && inferred != GroundedType.ATOM) {
                            param.type = inferred
                            inferred
                        } else {
                            paramTypes[index]
                        }
                    } else {
                        paramTypes[index]
                    }
                }
            } else {
                paramTypes
            }

            // 2. Lift an ATOM/ANY return type to the resolved body type (an untyped `fib`'s
            //    body is Int), so the descriptor matches the returned value. Only the dynamic
            //    top is refined, never toward a SeqType, so the fixpoint converges.
            val bodyType = inferReturnFromBody(func)
            val refinedReturn = if ((currentReturn == GroundedType.ATOM || currentReturn == GroundedType.ANY) &&
                bodyType != null && bodyType != GroundedType.ATOM && bodyType != GroundedType.ANY &&
                bodyType !is SeqType
            ) {
                bodyType
            } else {
                currentReturn
            }

            val refinedTypes = refinedParams + refinedReturn
            if (refinedTypes != arrowType.types) {
                func.arrowType = ArrowType(refinedTypes)
                addResolvedFunction(def.owner, func)
                changed = true
            }
        }
        return changed
    }

    /**
     * Pin still-untyped variable operands of arithmetic to a numeric type, so an untyped
     * `(+ $x $x)` infers `$x: Int`. `+ - *` are Int unless a sibling is Double; `div`/`mod` are
     * Int. Both `.type` and `scope.data` are written, so [refineFunctionArrowTypes] can lift the
     * type onto the parameter.
     */
    private fun inferArithmeticOperandTypes(op: String, operands: List<Atom>, scope: Scope) {
        val numeric = when {
            op == Predefined.DIV || op == Predefined.MOD -> GroundedType.INT
            operands.any { it.type == GroundedType.DOUBLE } -> GroundedType.DOUBLE
            else -> GroundedType.INT
        }
        operands.forEach {
            if (it is Variable && it.type == null) {
                it.type = numeric
                scope.data[it.name] = numeric
            }
        }
    }

    /**
     * Whether a grounded arithmetic op has a known non-numeric operand (`String`) — an eval-time
     * type error; hyperon yields `(Error <expr> (BadArgType <pos> Number <actual>))`. The caller
     * stamps such a node `ATOM`, where codegen emits the `(Error …)`.
     */
    private fun hasGroundedArithmeticTypeError(operands: List<Atom>): Boolean =
        operands.any { it.type == GroundedType.STRING }

    /**
     * Whether an arithmetic operand can never be a number: a bare [Symbol] (`(+ ln 2)`) or a free
     * run variable. hyperon leaves such an application unreduced, so the caller stamps it `ATOM`
     * and codegen quotes it.
     */
    private fun hasUnreducibleArithmeticOperand(operands: List<Atom>, scope: Scope): Boolean =
        operands.any { it is Symbol || isFreeRunVariable(it, scope) }

    /**
     * A variable with no binder at all: it occurs in a top-level `!`-run (`__main_N` has no
     * parameters) and is not in scope, so `(> 4 (+ $x 2))` stays unreduced.
     *
     * Restricted to run functions: elsewhere an untyped variable is a parameter or a destructured
     * binding (not in `scope.data` until pinned), which [inferArithmeticOperandTypes] must pin.
     */
    private fun isFreeRunVariable(atom: Atom, scope: Scope): Boolean =
        atom is Variable && scope[atom.name] == null &&
            (scope.functionDefinition as? FunctionDefinition)
                ?.name?.startsWith(FunctionRewriter.MAIN) == true

    /**
     * An arithmetic form that cannot be computed — `(+ ln 2)`, see [hasUnreducibleArithmeticOperand].
     * An enclosing comparison then stays inert as a whole: `(> 4 (+ ln 2))`. Tested structurally,
     * not by the `ATOM` type, which many comparable operands legitimately have.
     */
    private fun isUnreducibleArithmetic(atom: Atom, scope: Scope): Boolean =
        atom is Expression && arithmeticOpName(atom.atoms.firstOrNull()) != null &&
            hasUnreducibleArithmeticOperand(atom.arguments(), scope)

    /** The surface name of an arithmetic head, whether stored as [Special] or [Symbol]. */
    private fun arithmeticOpName(head: Atom?): String? {
        val name = when (head) {
            is Special -> head.value
            is Symbol -> head.name
            else -> null
        }
        return name?.takeIf {
            it == Predefined.PLUS || it == Predefined.MINUS || it == Predefined.TIMES ||
                it == Predefined.DIVIDE || it == Predefined.DIV || it == Predefined.MOD
        }
    }

    /**
     * `==`/`!=` are grounded `(-> $t $t Bool)`. Detects a statically known numeric-vs-`String`
     * mismatch, which hyperon reports as `(Error <expr> (BadArgType <pos> Number String))`.
     * Gradual or reference operand types are not flagged.
     */
    private fun hasGroundedComparisonTypeError(lhs: Atom, rhs: Atom): Boolean {
        fun isNumeric(t: Atom?) =
            t == GroundedType.INT || t == GroundedType.LONG || t == GroundedType.DOUBLE
        val lt = lhs.type
        val rt = rhs.type
        return (lt == GroundedType.STRING && isNumeric(rt)) ||
            (rt == GroundedType.STRING && isNumeric(lt))
    }

    /**
     * Infer a function's return type from the result-position types in its body, unifying the
     * branches of an `if`/Match. A self-recursive call still typed Atom/Any/null contributes
     * nothing (least fixpoint), so gcd's `(if (== $b 0) $a (gcd $b (mod $a $b)))` yields Int.
     * Returns the plain body type when no branch is informative.
     */
    private fun inferReturnFromBody(func: FunctionDefinition): Atom? {
        val types = mutableListOf<Atom>()
        collectResultTypes(func.body, func.name, types)
        if (types.isEmpty()) return func.body.type
        return types.reduce { acc, t -> unifyType(acc, t) }
    }

    private fun collectResultTypes(atom: Atom, funcName: String, acc: MutableList<Atom>) {
        when (atom) {
            is Expression -> {
                val head = atom.atoms.firstOrNull()
                if ((head as? Special)?.value == Predefined.IF && atom.atoms.size == 4) {
                    collectResultTypes(atom.atoms[2], funcName, acc)
                    collectResultTypes(atom.atoms[3], funcName, acc)
                    return
                }
                val type = atom.type
                val isSelfRecursive = (head as? Symbol)?.name == funcName
                val isUnrefinedTop =
                    type == null || type == GroundedType.ATOM || type == GroundedType.ANY
                if (isSelfRecursive && isUnrefinedTop) return
                type?.let { acc.add(it) }
            }

            is Match -> atom.branches.forEach { collectResultTypes(it.body, funcName, acc) }
            else -> atom.type?.let { acc.add(it) }
        }
    }

    /**
     * A comparison forces both operands to a common type: an untyped variable opposite a concrete
     * grounded type is pinned to it (`(== $m 0)` infers `$m: Int`). Atom-typed operands are left
     * alone, and `(== $x Foo)` propagates nothing.
     */
    private fun propagateComparisonOperandType(lhs: Atom, rhs: Atom, scope: Scope) {
        fun pin(variable: Atom, other: Atom) {
            val t = other.type ?: return
            if (t == GroundedType.ATOM || t == GroundedType.ANY) return
            if (variable is Variable && variable.type == null) {
                variable.type = t
                scope.data[variable.name] = t
            }
        }
        pin(lhs, rhs)
        pin(rhs, lhs)
    }

    private fun collectVariableTypes(atom: Atom, result: MutableMap<String, Atom>) {
        when (atom) {
            is Variable -> {
                if (atom.type != null && atom.type != GroundedType.ATOM) {
                    result[atom.name] = atom.type!!
                }
            }

            is Expression -> atom.atoms.forEach { collectVariableTypes(it, result) }
            is Match -> atom.branches.forEach { branch ->
                branch.cond?.let { collectVariableTypes(it, result) }
                collectVariableTypes(branch.body, result)
            }

            is Lambda -> {
                atom.params.forEach { collectVariableTypes(it, result) }
                collectVariableTypes(atom.body, result)
            }

            else -> {}
        }
    }

    /**
     * Report unresolved symbol-headed calls in executable position of the generated entry points
     * (`__main`, `__main_*`). User functions are not checked, since symbolic code is legitimate.
     */
    private fun validateExecutableCalls(source: ParsedSource) {
        source.code.forEach { atom ->
            val function = atom as? FunctionDefinition ?: return@forEach
            if (!isExecutableEntryPoint(function.name)) return@forEach
            validateExecutableAtom(function.body)
        }
    }

    private fun isExecutableEntryPoint(functionName: String): Boolean =
        functionName == FunctionRewriter.MAIN || functionName.startsWith("${FunctionRewriter.MAIN}_")

    private fun validateExecutableAtom(atom: Atom) {
        when (atom) {
            is Expression -> validateExecutableExpression(atom)
            is Lambda -> validateExecutableAtom(atom.body)
            is Match -> atom.branches.forEach { branch ->
                branch.cond?.let { validateExecutableAtom(it) }
                validateExecutableAtom(branch.body)
            }
            else -> { /* literals, variables, symbols in value position are fine */ }
        }
    }

    private fun validateExecutableExpression(expression: Expression) {
        if (expression.atoms.isEmpty()) return

        when (val head = expression.atoms[0]) {
            is Special -> validateSpecialExpression(expression, head)
            is Variable -> expression.arguments().forEach { validateExecutableAtom(it) }
            is Lambda -> {
                validateExecutableAtom(head.body)
                expression.arguments().forEach { validateExecutableAtom(it) }
            }
            is Symbol -> {
                val resolved = expression.resolved
                if (resolved != null) {
                    validateResolvedCallArguments(expression, resolved)
                    return
                }

                if (expression.type == GroundedType.ATOM) {
                    return
                }

                messageCollector.add(CannotResolveSymbolMessage(head.name, head.position ?: expression.position))
                expression.arguments().forEach { validateExecutableAtom(it) }
            }
            else -> {
                expression.arguments().forEach { validateExecutableAtom(it) }
            }
        }
    }

    private fun validateResolvedCallArguments(expression: Expression, resolved: ResolvedSymbol) {
        val paramTypes = resolved.arrowType()?.types?.dropLast(1).orEmpty()
        expression.arguments().forEachIndexed { index, arg ->
            val paramType = paramTypes.getOrNull(index)
            if (paramType == GroundedType.ATOM) return@forEachIndexed
            validateExecutableAtom(arg)
        }
    }

    private fun validateSpecialExpression(expression: Expression, special: Special) {
        // Quoted content is data, not executable code.
        if (special.value == Predefined.QUOTE) return
        expression.arguments().forEach { validateExecutableAtom(it) }
    }

    /**
     * Extract each run step of the generated `__main` `run-seq` body into a helper function
     * `__main_N` and call it in place. Purely operational: run order and results are unchanged.
     */
    private fun normalizeMainForCodegen(source: ParsedSource): ParsedSource {
        val code = mutableListOf<Atom>()
        source.code.forEach {
            if (it is FunctionDefinition && it.name == FunctionRewriter.MAIN) {
                val atoms = (it.body as Expression).atoms
                if (atoms.size != 1) {
                    var count = 0

                    val calls = atoms.drop(1).map { atom ->
                        val fnName = "__main_${count++}"
                        val def = FunctionDefinition(
                            fnName,
                            listOf(),
                            ArrowType(atom.type ?: GroundedType.ATOM),
                            atom,
                            position = atom.position
                        )
                        resolveFunctionDefinition(source.getJvmClassName(), def)
                        code.add(def)
                        Expression(Symbol(fnName))
                    }
                    val def = FunctionDefinition(
                        FunctionRewriter.MAIN,
                        listOf(),
                        null,
                        Expression(
                            listOf(Special(Predefined.RUN_SEQ)) + calls,
                            position = calls.getOrNull(0)?.position
                        ),
                        position = calls.getOrNull(0)?.position
                    )
                    code.add(def)
                }
            } else {
                code.add(it)
            }
        }

        return ParsedSource(source.filename, code)
    }


    fun resolveRecursively(source: ParsedSource): ParsedSource {
        main = source.code.find { it is FunctionDefinition && it.name == FunctionRewriter.MAIN } as? FunctionDefinition
        resolveSource(source)
        typeInferenceLoop(source)
        // Refine ATOM params and ATOM/ANY return types from body types, re-resolving between
        // rounds so a refined type reaches its call sites. Monotonic; the bound is a safety net.
        var round = 0
        do {
            val changed = refineFunctionArrowTypes()
            resolveSource(source)
            round++
        } while (changed && round < 16)
        val normalizedMain = normalizeMainForCodegen(source)
        // Annotate before the post-resolve rewriters, which must not see shadowed definitions.
        // The warning is reported at the end, after `messageCollector.clear()`.
        markDefinitionsShadowedByRuntime(normalizedMain)
        val postprocessed = applyPostResolveRewriters(normalizedMain)
        messageCollector.clear()
        registerUntypedFunctions(postprocessed)
        resolveSource(postprocessed)
        validateExecutableCalls(postprocessed)
        defaultUntypedToAtom(postprocessed)
        markDefinitionsShadowedByRuntime(postprocessed)
        reportDefinitionsShadowedByRuntime(postprocessed)
        return postprocessed
    }

    /**
     * Mark `=` rules whose name and arity JeTTa grounds natively: [resolve] consults
     * [systemFunctions] first, so no call site can reach them (the reference stdlib redefines
     * `cdr-atom`, `case`, `collapse`, … this way). Codegen emits no method for them; the rule
     * still reaches the space, so the reflective path is unaffected.
     */
    private fun markDefinitionsShadowedByRuntime(source: ParsedSource) {
        source.code.filterIsInstance<FunctionDefinition>().forEach { def ->
            if (def.isShadowedByRuntime()) return@forEach
            val builtin = systemFunctions[def.name] ?: return@forEach
            // Shadowing is per name and arity: a rule `(= (div $x $y $accum) …)` is reachable
            // beside the grounded two-argument `div`.
            if (builtinArity(builtin) != def.params.size) return@forEach
            def.annotations.add(PredefinedAtoms.SHADOWED_BY_RUNTIME)
        }
    }

    /**
     * How many arguments a builtin takes. Read off the JVM descriptor (its last entry is the
     * return type) rather than the `arrowType`, which is null for some system functions.
     */
    private fun builtinArity(builtin: ResolvedSymbol): Int =
        builtin.jvmMethod.descriptor.parseDescriptor().size - 1

    /**
     * The warning for [markDefinitionsShadowedByRuntime], reported separately so it survives
     * `messageCollector.clear()`.
     */
    private fun reportDefinitionsShadowedByRuntime(source: ParsedSource) {
        source.code.filterIsInstance<FunctionDefinition>()
            .filter { it.isShadowedByRuntime() }
            .forEach { messageCollector.add(ShadowedByBuiltinMessage(it.name, it.position)) }
    }

    /**
     * Give every user function still lacking an arrowType — `(= (I $x) $x)`,
     * `(= (hide $x) (empty))` — an Atom signature and register it, so the final [resolveSource]
     * links its calls instead of leaving them inert. Must run before call-site resolution, unlike
     * [defaultUntypedToAtom].
     */
    private fun registerUntypedFunctions(source: ParsedSource) {
        val owner = source.getJvmClassName()
        source.code.forEach { fd ->
            if (fd is FunctionDefinition && fd.name != FunctionRewriter.MAIN && fd.arrowType == null) {
                val paramTypes = fd.params.map { it.type ?: GroundedType.ATOM }
                val returnType = fd.body.type ?: GroundedType.ATOM
                fd.arrowType = ArrowType(paramTypes + returnType)
                addResolvedFunction(owner, fd)
            }
        }
    }

    /**
     * Walk the entire IR tree and default any remaining null types to Atom.
     * In MeTTa, untyped values are dynamically typed — Atom on the JVM.
     * This guarantees the backend never sees null types.
     */
    private fun defaultUntypedToAtom(source: ParsedSource) {
        source.code.forEach { defaultUntypedToAtom(it) }
    }

    private fun defaultUntypedToAtom(atom: Atom) {
        when (atom) {
            is FunctionDefinition -> {
                atom.params.forEach { it.type = it.type ?: GroundedType.ATOM }
                defaultUntypedToAtom(atom.body)
                // As for Lambda below: build a missing arrowType from the defaulted params and
                // body; the backend requires one.
                if (atom.arrowType == null) {
                    val paramTypes = atom.params.map { it.type!! }
                    val returnType = atom.body.type ?: GroundedType.ATOM
                    atom.arrowType = ArrowType(paramTypes + returnType)
                }
            }

            is Lambda -> {
                atom.params.forEach { it.type = it.type ?: GroundedType.ATOM }
                if (atom.arrowType == null) {
                    val paramTypes = atom.params.map { it.type!! }
                    val returnType = atom.body.type ?: GroundedType.ATOM
                    atom.arrowType = ArrowType(paramTypes + returnType)
                }
                atom.type = atom.type ?: atom.arrowType
                defaultUntypedToAtom(atom.body)
            }

            is Expression -> {
                atom.atoms.forEach { defaultUntypedToAtom(it) }
                atom.type = atom.type ?: GroundedType.ATOM
            }

            is Variable -> {
                atom.type = atom.type ?: GroundedType.ATOM
            }

            is Match -> {
                atom.branches.forEach { branch ->
                    branch.cond?.let { defaultUntypedToAtom(it) }
                    defaultUntypedToAtom(branch.body)
                }
            }

            is Symbol -> {
                atom.type = atom.type ?: GroundedType.ATOM
            }

            else -> { /* Grounded literals, etc. — already typed */
            }
        }
    }

    private fun updateFunction(owner: String, scope: Scope): Boolean {
        logger.debug { "Update: $scope" }
        if (scope.functionDefinition.arrowType != null) return true

        var isCompleted = true
        val types = mutableListOf<Atom>()
        scope.functionDefinition.params.forEach {
            val type = scope.data[it.name]
            if (type != null) {
                types.add(type)
            } else {
                isCompleted = false
            }
        }
        if (isCompleted) {
            val body = scope.functionDefinition.body
            resolveAtom(body, scope)
            val bodyType = body.type ?: inferBodyTypeFromMatch(body)
            if (bodyType != null) {
                body.type = bodyType
                types.add(bodyType)
                scope.functionDefinition.arrowType = ArrowType(types)
            }
            addResolvedFunction(owner, scope.functionDefinition as FunctionDefinition)
        } else {
            // Some params could not be inferred (e.g. they appear only inside quotes):
            // default them to Atom.
            val body = scope.functionDefinition.body
            resolveAtom(body, scope)
            val bodyType = body.type ?: inferBodyTypeFromMatch(body) ?: inferBodyType(body)
            if (bodyType != null) {
                body.type = bodyType
                val fallbackTypes = mutableListOf<Atom>()
                scope.functionDefinition.params.forEach {
                    val type = scope.data[it.name]
                    fallbackTypes.add(type ?: GroundedType.ATOM)
                }
                fallbackTypes.add(bodyType)
                scope.functionDefinition.arrowType = ArrowType(fallbackTypes)
                addResolvedFunction(owner, scope.functionDefinition as FunctionDefinition)
                isCompleted = true
            }
        }
        return isCompleted
    }

    /**
     * Try to determine the body type from simple expressions.
     * For Symbol constants (like T, F), the type is Atom.
     */
    private fun inferBodyType(body: Atom): Atom? {
        return when (body) {
            is Symbol -> GroundedType.ATOM
            is Variable -> body.type
            is Expression -> body.type
            else -> null
        }
    }

    /**
     * For Match bodies, try to find a type from any branch that has a resolved type.
     * Branches with Symbol constants (like T, F) are treated as Atom type.
     */
    private fun inferBodyTypeFromMatch(body: Atom): Atom? {
        if (body !is Match) return null
        for (branch in body.branches) {
            if (branch.body.type != null) return branch.body.type
            // A Symbol constant in a branch body should be Atom type
            if (branch.body is Symbol) return GroundedType.ATOM
            // A Variable with no inferred type defaults to Atom
            if (branch.body is Variable) return GroundedType.ATOM
        }
        // If all branches are match calls returning SeqType, use that
        for (branch in body.branches) {
            if (branch.body is Expression && branch.body.type is SeqType) return branch.body.type
        }
        return null
    }

    private fun resolveSource(source: ParsedSource) {
        val self = source.getJvmClassName()
        val schedule = importSchedule(source)
        gatedModules = schedule.values.mapTo(mutableSetOf()) { it.second }
        try {
            source.code.forEach {
                when (it) {
                    is FunctionDefinition -> {
                        // A `!`-run sees only what was imported into `&self` before it; an
                        // ordinary function keeps the unbounded view.
                        visibleOwners = runOrdinal(it.name)
                            ?.let { n -> visibleOwnersAt(self, schedule, n) }
                        resolveFunctionDefinition(self, it)
                    }

                    else -> TODO("it=$it")
                }
            }
        } finally {
            visibleOwners = null
            gatedModules = emptySet()
        }
    }

    /**
     * The source's `import!` directives keyed by the ordinal of the `!`-run (`__main_<k>`, in
     * source order) that performs them. Each entry is (target space, imported module); the target
     * is `&self`, a named space, or — for a directive spliced out of an imported module — that
     * module's name (see `ImportResolutionPass.rebindSelf`).
     */
    private fun importSchedule(source: ParsedSource): Map<Int, Pair<String, String>> = buildMap {
        source.code.forEach { atom ->
            val def = atom as? FunctionDefinition ?: return@forEach
            val ordinal = runOrdinal(def.name) ?: return@forEach
            val body = def.body as? Expression ?: return@forEach
            if (body.atoms.size != 3) return@forEach
            if ((body.atoms[0] as? Symbol)?.name != Visibility.IMPORT) return@forEach
            val target = (body.atoms[1] as? Symbol)?.name ?: return@forEach
            val module = (body.atoms[2] as? Symbol)?.name ?: return@forEach
            put(ordinal, target to module)
        }
    }

    /** `__main_7` -> 7; any other function (including `__main` itself) -> null. */
    private fun runOrdinal(name: String): Int? =
        if (name.startsWith(Visibility.RUN_PREFIX)) name.removePrefix(Visibility.RUN_PREFIX).toIntOrNull() else null

    /**
     * Which modules a run at [ordinal] may resolve against: [self], plus the transitive closure
     * of the imports performed strictly before it (an imported module brings its own imports).
     * An import into a named space contributes only if that space is itself reachable.
     */
    private fun visibleOwnersAt(
        self: String,
        schedule: Map<Int, Pair<String, String>>,
        ordinal: Int,
    ): Set<String> {
        val visible = mutableSetOf(self)
        val edges = schedule.filterKeys { it < ordinal }.values
        var changed = true
        while (changed) {
            changed = false
            edges.forEach { (target, module) ->
                val targetName = if (target == Visibility.SELF) self else target
                if (targetName in visible && visible.add(module)) changed = true
            }
        }
        return visible
    }

    fun resolveFunctionDefinition(owner: String, functionDefinition: FunctionDefinition) {
        if (functionDefinition.returnType != null) addResolvedFunction(owner, functionDefinition)
        functionDefinition.typedParameters?.forEach {
            functionDefinition.params.find { v -> v.name == it.name }?.type = it.type
        }
        val scope = Scope(functionDefinition)
        resolveAtom(functionDefinition.body, scope)
        // Infer a missing arrowType from the body, e.g. for `(= (And T T) T)`.
        if (functionDefinition.arrowType == null && functionDefinition.name != FunctionRewriter.MAIN) {
            val bodyType = functionDefinition.body.type
                ?: inferBodyTypeFromMatch(functionDefinition.body)
                ?: inferBodyType(functionDefinition.body)
            if (bodyType != null) {
                functionDefinition.body.type = bodyType
                // The scope holds types inferred from body occurrences, which are distinct
                // Variable objects from the head params.
                val types = functionDefinition.params.map {
                    it.type ?: scope.data[it.name] ?: GroundedType.ATOM
                } + bodyType
                functionDefinition.arrowType = ArrowType(types)
                addResolvedFunction(owner, functionDefinition)
            }
        }
        definedFunctions[functionDefinition.name] = SymbolDef(owner, functionDefinition)
    }

    private fun isAssignableFrom(left: Atom, right: Atom): Boolean {
        // Atom and Any are the dynamic top: anything is assignable (primitives are boxed).
        if (left == GroundedType.ANY || left == GroundedType.ATOM) return true
        return left == right
    }

    /**
     * Within an inert data constructor, resolve reducible sub-calls (applicative order)
     * while leaving genuine data untouched. Descends through nested data constructors; when
     * a sub-expression's head is a KNOWN function it is resolved as a call (so it carries
     * `.resolved` + a concrete type and codegen evaluates it), otherwise the sub-atom stays
     * inert. Pure symbols/literals/variables are left as-is.
     */
    private fun resolveNestedCallsInData(
        atom: Atom,
        scope: Scope,
        executeSpecialHeads: Boolean = false
    ) {
        if (atom !is Expression) return
        val head = atom.atoms.firstOrNull()
        val headName = (head as? Symbol)?.name
        // [executeSpecialHeads] also executes Special-headed sub-forms (`(ln (+ 2 2))` → `(ln 4)`).
        // Off by default: in a data template like `(stv (* 0.8 (s-tv (TV …))) …)` the `(* …)`
        // may hold unbound variables.
        val specialIsExecutable = executeSpecialHeads && head is Special
        if (specialIsExecutable || (headName != null && resolve(headName) != null)) {
            resolveExpression(atom, scope)
        } else {
            atom.atoms.forEach { resolveNestedCallsInData(it, scope, executeSpecialHeads) }
        }
    }

    private fun resolveAtom(atom: Atom, scope: Scope, suggestedType: Atom? = null) {
        logger.trace { "Resolving atom: $atom" }
        when (atom) {
            is Expression -> {
                // With expected type Atom and an unknown head, this is data (a constructor).
                // A Special head (flat-map?/if/arithmetic/…) is always executable.
                val head = atom.atoms.firstOrNull()
                if (suggestedType == GroundedType.ATOM && head !is Special &&
                    resolve((head as? Symbol)?.name ?: "") == null
                ) {
                    atom.type = GroundedType.ATOM
                    // Applicative order: calls nested in data are still reduced —
                    // `(Cons (Bind $x (ev $e $env)) …)` stores the value of `(ev …)`. The head
                    // is scanned too: in `((add-atom …) (remove-atom …))` it is a call.
                    atom.atoms.forEach { resolveNestedCallsInData(it, scope) }
                } else {
                    resolveExpression(atom, scope)
                }
            }

            is Variable -> {
                val data = scope[atom.name]
                if (data != null) {
                    atom.type = data.second
                    atom.scope = data.first.body as? Expression
                    if (suggestedType != null && atom.type != null && !isAssignableFrom(suggestedType, atom.type!!)) {
                        if (atom.type == GroundedType.ATOM) {
                            atom.type = suggestedType
                            scope.data[atom.name] = suggestedType
                        } else {
                            messageCollector.add(IncompatibleTypesMessage(suggestedType, atom.type!!, atom.position))
                        }
                    }
                } else {
                    // Not in scope — e.g. a match-time pattern variable. Default to Atom.
                    atom.type = atom.type ?: GroundedType.ATOM
                }
            }

            is Grounded<*> -> {
                if (suggestedType != null && !isAssignableFrom(suggestedType, atom.type!!)) {
                    messageCollector.add(IncompatibleTypesMessage(suggestedType, atom.type!!, atom.position))
                    return
                }
            }

            is Lambda -> {
                atom.arrowType = atom.arrowType ?: suggestedType as? ArrowType
                atom.type = atom.arrowType ?: suggestedType
                atom.params.forEachIndexed { index, variable ->
                    // A lambda may have more parameters than its suggested type declares: the
                    // branch lambdas of `letMatch` / `unifyMatch` take one per pattern variable.
                    // Those carry match bindings, typed `Atom`.
                    variable.type = atom.arrowType?.types?.getOrNull(index) ?: GroundedType.ATOM
                }
                val lambdaTypeInfo = createLambdaTypeInfo(scope, atom)
                resolveAtom(atom.body, lambdaTypeInfo)
            }

            is Symbol -> {
                if (atom.name == Predefined.SELF) {
                    return
                }
                if (suggestedType == GroundedType.ATOM || suggestedType == GroundedType.ANY) {
                    atom.type = GroundedType.ATOM
                    return
                }
                val def = definedFunctions[atom.name]
                if (def == null) {
                    // Without a suggested type this is a plain symbol constant (T, F).
                    // A builtin's name where a function is expected — `(apply not False)` — is
                    // data here, applied later by variable-head dispatch.
                    if (suggestedType is ArrowType && isBuiltinName(atom.name)) {
                        atom.type = GroundedType.ATOM
                        return
                    }
                    if (suggestedType != null) {
                        messageCollector.add(CannotResolveSymbolMessage(atom.name, atom.position))
                    }
                    return
                }
                // Where no function is expected, the name is the symbol, as in the reference:
                // `(justdata f 2)` is data holding `f`.
                if (suggestedType !is ArrowType) {
                    atom.type = GroundedType.ATOM
                    return
                }
                // A function's name passed to an arrow-typed parameter eta-expands into
                // `(\ params (f params))` below.
                val declared = def.arrowType
                if (suggestedType != null && declared != null && suggestedType != declared) {
                    messageCollector.add(IncompatibleTypesMessage(suggestedType, declared, atom.position))
                    return
                }
                if (declared == null) {
                    // Untyped callee: the name stays a plain atom, reduced by runtime dispatch.
                    atom.type = GroundedType.ATOM
                    return
                }
                val params = def.parameterVariables()
                val wrapper = Lambda(
                    params,
                    declared,
                    Expression(listOf(atom) + params, declared.types.last(), null, atom.position),
                    position = atom.position
                )
                resolveAtom(wrapper, scope, suggestedType)
                replaceNode(atom, wrapper)
            }

            is Match -> {
                atom.branches.forEach { branch ->
                    if (branch.cond != null) resolveAtom(branch.cond!!, scope)
                    resolveAtom(branch.body, scope)
                }
            }

            is ArrowType -> {
                // An ArrowType in value position, e.g. `(-> Number Number Number)` as an
                // `assertEqual` operand, is inert data.
                atom.type = atom.type ?: GroundedType.ATOM
            }

            is Special -> {
                // A bare Special in value position is an operator used as data — e.g. in
                // `(superpose (+ - *))`, later applied via variable-head dispatch. Heads are
                // handled by the Expression case.
                atom.type = atom.type ?: GroundedType.ATOM
            }

            else -> TODO("atom=$atom -> $scope -> ${atom.javaClass}")
        }
    }

    private fun replaceNode(from: Atom, to: Atom) {
        nodesToReplace[from] = to
    }

    private fun applyPostResolveRewriters(source: ParsedSource): ParsedSource {
        val rewriter = CompositeRewriter()
        rewriter.add { ReplaceNodesRewriter(nodesToReplace) }
        rewriter.add { MarkMultivaluedFunctionsRewriter(functions) }
        rewriter.add { LowerAssertExpressionsRewriter() }
        rewriter.add { QuotePureSymbolicBodiesRewriter() }
        rewriter.add { CanonicalFormRewriter(this) }
        val res = rewriter.rewrite(source)
        return res
    }

    private fun createLambdaTypeInfo(parentScope: Scope, lambda: Lambda): Scope = parentScope.join(lambda)


    private fun resolveExpression(expression: Expression, scope: Scope) {
        logger.trace { "Resolving expression: $expression" }
        if (!scope.isProvided &&
            scope.functionDefinition is FunctionDefinition &&
            scope.functionDefinition.name != FunctionRewriter.MAIN
        ) {
            logger.debug { "Add $expression >> $scope" }
            unresolvedElements[expression.id] = AtomWithTypeInfo(expression, scope)
        }
        if (expression.atoms.isEmpty()) {
            // Empty `()` — pure data. Used by `(quote ())` and similar.
            expression.type = GroundedType.ATOM
            return
        }
        // A grounded operator applied to the wrong number of operands is data, as with the
        // arity guard on user functions below: leave it inert and resolve its contents.
        if (expression.isMisappliedSpecial()) {
            expression.type = GroundedType.ATOM
            expression.arguments().forEach { resolveAtom(it, scope) }
            return
        }
        when (val atom = expression.atoms[0]) {
            is Symbol -> {
                val resolved = resolve(atom.name, expression.arguments().size)
                val expectedArity = resolved?.arrowType()?.let { it.types.size - 1 }
                if (resolved != null && expectedArity != null &&
                    expression.arguments().size != expectedArity
                ) {
                    // Arity mismatch (user or system function) — `(S Z)` for 3-ary S, or a
                    // partial `(K $x)` — is inert data, not an invokable call. `resolved` stays
                    // null; runtime dispatch (JettaCallSite) may still reduce it via a space rule.
                    expression.type = GroundedType.ATOM
                    expression.arguments().forEach { resolveAtom(it, scope) }
                } else if (resolved != null) {
                    val arrowType = resolved.arrowType()
                    expression.arguments().mapIndexed { index, arg ->
                        if (atom.name == SUPERPOSE && arg is Expression) {
                            // `superpose` enumerates its argument tuple as data: in
                            // `(superpose (+ - *))` the operators are not executed. Keyed on the
                            // callee, not on an ATOM-typed parameter. Symbol-headed calls inside
                            // the tuple are still reduced.
                            arg.type = GroundedType.ATOM
                            arg.atoms.forEach { resolveNestedCallsInData(it, scope) }
                        } else {
                            resolveAtom(arg, scope, arrowType.types[index])
                        }
                    }
                    expression.resolved = resolved
                    expression.type = resolved.arrowType().types.last()
                    // Capture match patterns for pre-building indices
                    if (atom.name == "match" && expression.arguments().size >= 2) {
                        val quote = expression.arguments()[1]
                        if (quote is Expression) {
                            // (quote ...)
                            val pattern = quote.arguments()[0]
                            if (pattern is Expression) {
                                matchPatterns.add(pattern)
                            }
                        }
                    }
                } else {
                    // A name not yet visible here (its module is imported further down) loses
                    // the `.resolved` and type an earlier round — run before `__main` was split
                    // into ordinals — stamped on it. An unresolved application is data: ATOM.
                    if (isShadowedByVisibility(atom.name)) {
                        expression.resolved = null
                        expression.type = GroundedType.ATOM
                    }
                    // Always track as unresolved so subsequent passes can retry
                    unresolvedElements[expression.id] = AtomWithTypeInfo(expression, scope)
                    if (definedFunctions[atom.name] == null) {
                        // In a function with a Match body, or with an Atom-typed param, an
                        // unresolved head is a data constructor (And, Pair), not an error.
                        if ((scope.functionDefinition is FunctionDefinition &&
                                    scope.functionDefinition.body is Match) ||
                            scope.functionDefinition.params.any { it.type == GroundedType.ATOM }
                        ) {
                            expression.type = GroundedType.ATOM
                            expression.arguments().forEach { resolveAtom(it, scope) }
                        } else {
                            // An unresolved head is data — in the reference a head with no `=`
                            // rule leaves the application inert. Reported only where JeTTa cannot
                            // represent that: see [demandsGroundedResult].
                            if (demandsGroundedResult(scope)) {
                                messageCollector.add(CannotResolveSymbolMessage(atom.name, atom.position))
                            }
                            // An unknown head does not suppress reduction of its arguments:
                            // `(ln (+ 2 2))` → `(ln 4)`. [resolveNestedCallsInData] leaves genuine
                            // data, such as a bare function name, alone.
                            expression.type = GroundedType.ATOM
                            expression.arguments().forEach {
                                resolveNestedCallsInData(it, scope, executeSpecialHeads = true)
                            }
                        }
                    }
                }
            }

            is Special -> when (atom.value) {
                Predefined.IF -> {
                    val (_, cond, thenBranch, elseBranch) = expression.atoms
                    resolveAtom(cond, scope)
                    resolveAtom(thenBranch, scope)
                    resolveAtom(elseBranch, scope)
                    // A branch may still be untyped (an unresolved call); fall back to ATOM.
                    val thenT = thenBranch.type ?: GroundedType.ATOM
                    val elseT = elseBranch.type ?: GroundedType.ATOM
                    // A homogenized multivalued `if` (CanonicalFormRewriter seq-wraps its scalar
                    // arm) is a SeqType, and both arms must share one element type for the
                    // consuming lambda: re-pin the seq-wrapped arm to the more specific one.
                    if (thenT is SeqType || elseT is SeqType) {
                        val thenE = (thenT as? SeqType)?.elementType ?: thenT
                        val elseE = (elseT as? SeqType)?.elementType ?: elseT
                        val elem = mostSpecificElementType(thenE, elseE)
                        val seqType = SeqType(elem)
                        if (thenBranch.isSeqArtifact()) thenBranch.type = seqType
                        if (elseBranch.isSeqArtifact()) elseBranch.type = seqType
                        expression.type = seqType
                    } else {
                        expression.type = unifyType(thenT, elseT)
                    }
                }

                Predefined.COND_EQ,
                Predefined.COND_NEQ -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    // A numeric-vs-String mismatch is stamped ATOM, so codegen emits the
                    // `(Error …)` atom instead of a Bool comparison.
                    if (hasGroundedComparisonTypeError(lhs, rhs)) {
                        expression.type = GroundedType.ATOM
                    } else {
                        propagateComparisonOperandType(lhs, rhs, scope)
                        expression.type = GroundedType.BOOLEAN
                    }
                }

                Predefined.COND_LT,
                Predefined.COND_GT,
                Predefined.COND_LE,
                Predefined.COND_GE -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    propagateComparisonOperandType(lhs, rhs, scope)
                    // An uncomputable operand leaves the whole form inert: `(> 4 (+ ln 2))`.
                    // Unlike `==`/`!=`, order comparisons have no symbolic fallback.
                    expression.type =
                        if (isUnreducibleArithmetic(lhs, scope) || isUnreducibleArithmetic(rhs, scope)) {
                            GroundedType.ATOM
                        } else {
                            GroundedType.BOOLEAN
                        }
                }

                Predefined.TIMES, Predefined.MINUS, Predefined.PLUS -> {
                    val operands = expression.arguments()
                    operands.forEach { resolveAtom(it, scope) }
                    if (hasGroundedArithmeticTypeError(operands) ||
                        hasUnreducibleArithmeticOperand(operands, scope)
                    ) {
                        expression.type = GroundedType.ATOM
                    } else {
                        inferArithmeticOperandTypes(atom.value, operands, scope)
                        val hasDouble = operands.any { it.type == GroundedType.DOUBLE }
                        expression.type = if (hasDouble) GroundedType.DOUBLE else GroundedType.INT
                    }
                }

                Predefined.DIVIDE -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    expression.type = GroundedType.DOUBLE
                }

                Predefined.DIV, Predefined.MOD -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    inferArithmeticOperandTypes(atom.value, listOf(lhs, rhs), scope)
                    expression.type = GroundedType.INT
                }

                Predefined.RUN_SEQ -> {
                    expression.arguments().forEach {
                        resolveAtom(it, scope)
                    }
                    expression.type = expression.atoms.last().type
                    scope.functionDefinition.arrowType = expression.type?.let {
                        ArrowType(listOf(it))
                    }
                }

                Predefined.NOT -> {
                    resolveAtom(expression.atoms[1], scope)
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.AND, Predefined.OR, Predefined.XOR -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.SEQ -> {
                    expression.type = resolveList(expression, scope)
                }

                Predefined.MAP_ -> {
                    val lambda = expression.arguments()[0] as Lambda
                    resolveAtom(lambda, scope)
                    expression.arguments().drop(1).forEach { resolveAtom(it, scope) }
                    val bodyType = lambda.body.type ?: GroundedType.ATOM
                    // A lambda whose body is a Unit call — `(map? (\ _x (println _x)) (pick))` —
                    // must still return a reference for the `JettaFunction` SAM (codegen leaves
                    // a null placeholder after a void call), so its return is retyped ANY.
                    val elementType = if (bodyType == GroundedType.UNIT) {
                        lambda.arrowType = lambda.arrowType?.let {
                            ArrowType(it.types.dropLast(1) + GroundedType.ANY)
                        }
                        GroundedType.ANY
                    } else bodyType
                    expression.type = SeqType(elementType, lambda.body.position)
                    expression.resolved = mapSymbol
                }

                Predefined.FLAT_MAP_ -> {
                    val lambda = expression.arguments()[0] as Lambda
                    resolveAtom(lambda, scope)
                    expression.arguments().drop(1).forEach { resolveAtom(it, scope) }
                    val bodyType = lambda.body.type ?: GroundedType.ATOM
                    // flat-map? flattens: a lambda returning List<B> gives List<B>, not
                    // List<List<B>>. A non-Seq body (degenerate) gets one Seq layer.
                    expression.type =
                        if (bodyType is SeqType) bodyType else SeqType(bodyType, lambda.body.position)
                    expression.resolved = flatMapSymbol
                }

                Predefined.QUOTE -> {
                    // A quoted form is inert data.
                    expression.type = GroundedType.ATOM
                }

                Predefined.ANNOTATION,
                Predefined.PATTERN,
                Predefined.TYPE,
                Predefined.ARROW -> {
                    // Specials used as data heads — curried `(= ((K $x) $y) …)`, meta-rule
                    // `(= (= $x $x) T)`, `(: (A B) …)`, `(@ …)`, a type form as a value.
                    expression.type = GroundedType.ATOM
                    expression.atoms.drop(1).forEach { resolveAtom(it, scope) }
                }

                else -> TODO("atom=$atom")
            }

            is Variable -> {
                resolveAtom(atom, scope)
                expression.arguments().forEach {
                    resolveAtom(it, scope)
                }
            }

            is Lambda -> {
                // Inline lambda application `((\ ($x …) body) arg …)`, a desugared `let`:
                // argument types flow onto the parameters, then the body is resolved; the
                // application has the body's type (possibly a SeqType).
                val args = expression.arguments()
                args.forEach { resolveAtom(it, scope) }
                if (atom.params.size == args.size) {
                    val paramTypes = atom.params.mapIndexed { index, param ->
                        param.type ?: args[index].type?.let { argType ->
                            // A multivalued argument is iterated by the lift, so the param is
                            // element-typed: `(let $e (gen $d) …)` binds each result.
                            if (argType is SeqType) argType.elementType else argType
                        } ?: GroundedType.ATOM
                    }
                    // Provisional arrowType so resolveAtom(lambda) stamps the params;
                    // the return slot is refined from the resolved body below.
                    atom.arrowType = ArrowType(paramTypes + GroundedType.ATOM)
                }
                resolveAtom(atom, scope)
                val bodyType = atom.body.type ?: GroundedType.ATOM
                atom.arrowType = ArrowType(atom.params.map { it.type ?: GroundedType.ATOM } + bodyType)
                atom.type = atom.arrowType
                expression.type = bodyType
            }

            is Expression -> {
                expression.type = GroundedType.ATOM
                expression.atoms.forEach { resolveAtom(it, scope) }
            }

            is Grounded<*>, is ArrowType -> {
                // A non-functional head — a literal `(2 7)` tuple, a `((-> A B) ...)` type
                // form — makes the expression inert data.
                expression.type = GroundedType.ATOM
                expression.atoms.forEach { resolveAtom(it, scope) }
            }

            else -> TODO("atom=$atom")
        }
    }

    private fun resolveList(expression: Expression, scope: Scope): Atom {
        var elementType: Atom? = null
        expression.arguments().forEach {
            resolveAtom(it, scope)
            // An element may be an untyped constructor symbol (a seq-wrapped `nil`): ATOM.
            elementType = unifyType(elementType, it.type ?: GroundedType.ATOM)
        }
        return SeqType(elementType ?: GroundedType.ATOM, expression.position)
    }

    private fun unifyType(lhsType: Atom?, rhsType: Atom): Atom {
        if (lhsType == null || lhsType == rhsType) return rhsType
        return GroundedType.ANY // FIXME: too narrow, please introduce NUMBER
    }

    // The more specific of two element types (Atom/ANY lose to a concrete type); conflicting
    // concrete types fall back to unifyType (ANY).
    private fun mostSpecificElementType(a: Atom, b: Atom): Atom = when {
        a == b -> a
        a == GroundedType.ATOM || a == GroundedType.ANY -> b
        b == GroundedType.ATOM || b == GroundedType.ANY -> a
        else -> unifyType(a, b)
    }

    // True for a `(seq …)` produced by rewriteIf's homogenization of a scalar `if` arm —
    // the arm whose element type should be re-pinned to match the other (List) arm.
    private fun Atom.isSeqArtifact(): Boolean =
        this is Expression && atoms.isNotEmpty() &&
                (atoms[0] as? Special)?.value == Predefined.SEQ

    fun resolve(name: String): ResolvedSymbol? =
        systemFunctions[name] ?: resolveUserFunction(name)

    /**
     * Resolve a call head knowing how many arguments the call site passes. A builtin wins a tie,
     * but not when its arity cannot serve the call: a user `(= (div $x $y $accum) …)` beside the
     * grounded two-argument `div`. Falls back to the by-name answer when neither arity matches.
     */
    fun resolve(name: String, arity: Int): ResolvedSymbol? {
        val system = systemFunctions[name]
        if (system != null && arityOf(system) == arity) return system
        val user = resolveUserFunction(name)
        if (user != null && arityOf(user) == arity) return user
        return system ?: user
    }

    private fun arityOf(symbol: ResolvedSymbol): Int? = symbol.arrowType()?.let { it.types.size - 1 }

    private fun resolveUserFunction(name: String): ResolvedSymbol? {
        val primary = primaryOwner(name) ?: return null
        val alternatives = visibleAlternativeOwners(name, primary)
        if (alternatives.isEmpty()) {
            return ResolvedSymbol(primary.toJvm(), primary.arrowType, primary.multivalued)
        }
        // Several visible modules define this name: the call answers the union of their results,
        // so it is multivalued and its result type is a bag.
        val arrowType = primary.arrowType?.let {
            ArrowType(it.types.dropLast(1) + SeqType(it.types.last()))
        }
        return ResolvedSymbol(primary.toJvm(), arrowType, true, alternatives.map { it.toJvm() })
    }

    /**
     * The owner a call to [name] links against: the single-owner entry when it is visible here,
     * otherwise any visible owner of that name — `resolvedFunctions` keeps only the last module
     * compiled, which need not be the one in scope.
     */
    private fun primaryOwner(name: String): SymbolDef? {
        val recorded = resolvedFunctions[name] ?: return null
        if (isOwnerVisible(recorded.owner)) return recorded
        return functionOwners[name].orEmpty().firstOrNull { isOwnerVisible(it.owner) }
    }

    /**
     * The other visible modules that define [name] — usually none. When two imported modules
     * both define `dup`, the reference keeps both rules in `&self` and unions their answers, so
     * the call site invokes every compiled method.
     *
     * Narrow on purpose:
     *  - only inside a `!`-run, over owners (primary included) in that run's visible set — not
     *    the permissive ungated owners of [isOwnerVisible], where a redefinition is not a union;
     *  - identical JVM descriptor, since the arguments are evaluated once for all owners;
     *  - scalar, non-void owners only: each contributes one element to the bag.
     */
    private fun visibleAlternativeOwners(name: String, primary: SymbolDef): List<SymbolDef> {
        val visible = visibleOwners ?: return emptyList()
        if (primary.owner !in visible) return emptyList()
        if (primary.arrowType == null || primary.multivalued) return emptyList()
        val descriptor = primary.descriptor ?: return emptyList()
        if (descriptor.endsWith(")V")) return emptyList()
        return functionOwners[name].orEmpty().filter {
            it.owner != primary.owner &&
                it.owner in visible &&
                it.arrowType != null &&
                !it.multivalued &&
                it.descriptor == descriptor
        }
    }

    /**
     * Ordered module visibility — the compile-time twin of the runtime watermark.
     *
     * A cross-module name resolves only in `!`-runs after its module's `import!`. This is the set
     * in effect for the definition being resolved; `null` means unbounded (ordinary functions,
     * and every caller outside [resolveSource]).
     */
    private var visibleOwners: Set<String>? = null

    /**
     * The modules this source names in an `import!`; only these are gated. Other owners stay
     * visible: the REPL compiles each input as its own class, and `compileMultipleSources` may
     * be handed unrelated files that see each other.
     */
    private var gatedModules: Set<String> = emptySet()

    private fun isOwnerVisible(owner: String): Boolean {
        val visible = visibleOwners ?: return true
        return owner in visible || owner !in gatedModules
    }

    /** True when [name] is defined but NO module defining it is visible at this point. */
    private fun isShadowedByVisibility(name: String): Boolean =
        systemFunctions[name] == null &&
            resolvedFunctions[name] != null &&
            primaryOwner(name) == null

    /**
     * Whether the enclosing scope's result must be a concrete JVM value that an inert Expression
     * cannot stand in for. Gates the "can not resolve symbol" diagnostic: an undefined head is
     * data in MeTTa, but `(: bar (-> Int)) (= (bar) (foo 1 2))` cannot represent it.
     */
    private fun demandsGroundedResult(scope: Scope): Boolean =
        when (scope.functionDefinition.returnType) {
            GroundedType.INT,
            GroundedType.LONG,
            GroundedType.DOUBLE,
            GroundedType.BOOLEAN,
            GroundedType.STRING -> true

            else -> false
        }

    private object Visibility {
        const val SELF = "&self"
        const val IMPORT = "import!"
        const val RUN_PREFIX = "${FunctionRewriter.MAIN}_"
    }

    private fun ResolvedSymbol.arrowType(): ArrowType = arrowType ?: jvmMethod.arrowType()

    private fun ResolvedSymbol.paramTypes(): List<Atom> =
        arrowType().types.dropLast(1)

    private fun Expression.arguments() = atoms.drop(1)
}