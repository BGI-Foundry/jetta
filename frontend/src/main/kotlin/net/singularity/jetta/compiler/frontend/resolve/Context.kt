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
    // Durable state — the resolved output of AOT, shared copy-on-write by [fork].
    private val symbols: SymbolTable,
    private val functions: MutableMap<String, FunctionDefinition>,
) {
    constructor(
        messageCollector: MessageCollector,
        mapImpl: JvmMethod? = null,
        flatMapImpl: JvmMethod? = null,
        space: Space,
    ) : this(messageCollector, mapImpl, flatMapImpl, space, SymbolTable(), mutableMapOf())

    val definedFunctions: MutableMap<String, SymbolDef> get() = symbols.definedFunctions

    private val logger = Logger.getLogger(Context::class.java)

    /** System function whose argument is a data tuple to enumerate (operator-as-data boundary). */
    private val SUPERPOSE = "superpose"
    // Transient working state of a resolve pass; never shared by [fork].
    private val unresolvedElements = mutableMapOf<Int, AtomWithTypeInfo>()
    // By identity: an equal term elsewhere (`(next 3)` quoted as an expected value) is not the node.
    private val nodesToReplace: MutableMap<Atom, Atom> = java.util.IdentityHashMap()
    private var main: FunctionDefinition? = null
    private val mapSymbol = mapImpl?.let { ResolvedSymbol(it, null, false) }
    private val flatMapSymbol = flatMapImpl?.let { ResolvedSymbol(it, null, false) }
    private val matchPatterns = mutableSetOf<Expression>()
    /**
     * The `(== $param PATTERN)` tests of clause conds (see [markClausePatternTests]), by identity: a
     * `==` a body writes over a variable is a value comparison, even when its right side has one.
     */
    private val clausePatternTests: MutableSet<Expression> = java.util.Collections.newSetFromMap(java.util.IdentityHashMap())

    private val typeInferrer = TypeInferrer(symbols, messageCollector) { it in clausePatternTests }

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
        symbols.fork(),
        OverlayMap(functions),
    )

    fun getSpace(): Space {
        if (matchPatterns.isNotEmpty()) {
            space.mkIndex(matchPatterns.distinct())
            matchPatterns.clear()
        }
        return space
    }

    fun clearMessages() {
        messageCollector.clear()
    }

    /** The module interface for everything resolved in this context; see [SymbolTable.linkerTable]. */
    fun linkerTable(): List<ModuleInterfaceEntry> = symbols.linkerTable()

    private data class AtomWithTypeInfo(val atom: Atom, val info: Scope)

    private fun addResolvedFunction(owner: String, func: FunctionDefinition) {
        logger.debug { "Registered function: ${func.name} :: ${func.arrowType ?: "untyped"} (owner=$owner)" }
        symbols.register(SymbolDef(owner, func))
        main?.let {
            val lastCall = when (it.body) {
                is Expression -> (it.body as Expression).atoms.last()
                else -> it.body
            }
            if (lastCall is Expression &&
                lastCall.headName() == func.name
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
        external.forEach { symbols.register(SymbolDef(source.getJvmClassName(), it)) }
    }

    /**
     * Register a previously compiled module from its `.jctx` interface: calls link against the
     * classes the entries name, without touching the module's source.
     *
     * The entries land in the same tables as source functions, so resolution, the multi-owner
     * union, the multivalued lift and the linker table treat them alike.
     */
    fun addLinkedModule(entries: List<ModuleInterfaceEntry>) {
        entries.forEach { entry ->
            val def = SymbolDef(entry.owner, func = null, linked = entry)
            logger.debug { "Linked function: ${entry.name} :: ${entry.declaredType ?: "untyped"} (owner=${entry.owner})" }
            symbols.register(def)
            symbols.definedFunctions[entry.name] = def
        }
    }

    /** Whether [name] is a registered builtin — not a user function this context resolves. */
    fun isSystemFunction(name: String): Boolean = symbols.systemFunction(name) != null

    fun addSystemFunction(resolvedSymbol: ResolvedSymbol) = symbols.addSystemFunction(resolvedSymbol)

    fun resolve(source: ParsedSource): ParsedSource {
        unresolvedElements.clear()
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
                    typeInferrer.inferType(data.atom, data.info)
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
        symbols.resolvedFunctions().forEach { def ->
            // A linked function's type is final.
            val func = def.func ?: return@forEach
            val arrowType = func.arrowType ?: return@forEach
            val paramTypes = arrowType.types.dropLast(1)
            val currentReturn = arrowType.types.last()

            // 1. Lift ATOM parameters to a concrete type collected from the body
            //    (e.g. `$n` typed Int by a comparison or an arithmetic operand).
            val refinedParams = if (paramTypes.any { it == GroundedType.ATOM }) {
                val inferred = mutableMapOf<String, Atom>()
                collectVariableTypes(func.body, inferred)
                func.params.mapIndexed { index, param ->
                    val type = inferred[param.name]
                    if (paramTypes[index] == GroundedType.ATOM && type != null && type != GroundedType.ATOM) {
                        param.type = type
                        type
                    } else paramTypes[index]
                }
            } else paramTypes

            // 2. Lift an ATOM/ANY return type to the resolved body type (an untyped `fib`'s
            //    body is Int), so the descriptor matches the returned value. Only the dynamic
            //    top is refined, never toward a SeqType, so the fixpoint converges.
            val bodyType = inferReturnFromBody(func)
            val refinedReturn =
                if (currentReturn.isDynamicTop() && bodyType != null && !bodyType.isDynamicTop() && bodyType !is SeqType) {
                    bodyType
                } else currentReturn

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
     * An untyped function's numeric parameter takes the join of the kinds its static callers pass
     * (see [CallSiteCensus]); `Number` when one passes an atom or a number of unknown kind, when
     * the name escapes, or when no call is known. The body said only "a number", from an operator
     * or a literal beside it, so `(= (inc $x) (+ $x 1))` called as `(inc 1.5)` takes a Double
     * and `(fib 30)` a Long. A declared signature is the program's, and kept.
     *
     * A fixpoint from below: a function's calls of itself are left out of the first round, since
     * their arguments were typed under the body's guess; each later round re-resolves the module
     * (bodies, then each numeric result from the body without its self-calls) and joins in what the
     * callers pass now. Kinds only rise, so it ends; the bound is a safety net.
     */
    private fun refineParameterKindsByCallers(source: ParsedSource, untyped: Map<String, FunctionDefinition>) {
        if (untyped.isEmpty()) return
        val owner = source.getJvmClassName()
        val spaceEscapes = CallSiteCensus(untyped).apply { space.getOwnAtoms().forEach(::scanSpaceAtom) }.escapes
        val kinds = mutableMapOf<String, MutableList<Atom?>>()
        for (round in 0 until 8) {
            val census = CallSiteCensus(untyped)
            source.code.forEach { if (it is FunctionDefinition) census.scanCode(it.body, it.name) }
            var changed = false
            for (f in untyped.values) {
                val arrow = f.arrowType ?: continue
                val params = arrow.types.dropLast(1)
                if (params.none { it.isNumberKind() }) continue
                val sites = census.calls[f.name].orEmpty().filter { round > 0 || it.first != f.name }
                val escapes = f.name in census.escapes || f.name in spaceEscapes ||
                    census.calls[f.name].orEmpty().none { it.first != f.name }
                val acc = kinds.getOrPut(f.name) { MutableList(params.size) { null } }
                val refined = params.mapIndexed { i, t ->
                    if (!t.isNumberKind()) return@mapIndexed t
                    val k = if (escapes) GroundedType.NUMBER
                    else sites.map { numericKindOf(it.second[i]) }.reduceOrNull(::joinNumericKinds) ?: t
                    (acc[i]?.let { joinNumericKinds(it, k) } ?: k).also { acc[i] = it }
                }
                if (refined != params) {
                    f.params.forEachIndexed { i, p -> p.type = refined[i] }
                    f.arrowType = ArrowType(refined + arrow.types.last())
                    addResolvedFunction(owner, f)
                    changed = true
                }
            }
            if (changed) resolveSource(source)
            for (f in untyped.values) {
                val arrow = f.arrowType ?: continue
                val result = arrow.types.last()
                if (!result.isNumberKind()) continue
                val body = inferReturnFromBody(f, ignoreSelfCalls = true)
                if (body.isNumberKind() && body != result) {
                    f.arrowType = ArrowType(arrow.types.dropLast(1) + body!!)
                    addResolvedFunction(owner, f)
                    changed = true
                }
            }
            if (!changed) break
            resolveSource(source)
        }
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
        val untyped = source.code.filterIsInstance<FunctionDefinition>()
            .filter { it.arrowType == null && !it.name.startsWith(FunctionRewriter.MAIN) }
            .associateBy { it.name }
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
        refineParameterKindsByCallers(source, untyped)
        val normalizedMain = normalizeMainForCodegen(source)
        // Annotate before the post-resolve rewriters, which must not see shadowed definitions.
        // The warning is reported at the end, after `messageCollector.clear()`.
        markDefinitionsShadowedByRuntime(normalizedMain, symbols)
        val postprocessed = applyPostResolveRewriters(normalizedMain)
        messageCollector.clear()
        registerUntypedFunctions(postprocessed)
        resolveSource(postprocessed)
        ExecutableCallValidator(messageCollector).validate(postprocessed)
        defaultUntypedToAtom(postprocessed)
        markDefinitionsShadowedByRuntime(postprocessed, symbols)
        reportDefinitionsShadowedByRuntime(postprocessed, messageCollector)
        return postprocessed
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
     * Give an untyped function the signature inferred for it so far. Done when every parameter
     * has a type; otherwise only once the body's type is known, the missing parameters (e.g.
     * ones used only inside quotes) defaulting to Atom.
     */
    private fun updateFunction(owner: String, scope: Scope): Boolean {
        logger.debug { "Update: $scope" }
        val func = scope.functionDefinition as FunctionDefinition
        if (func.arrowType != null) return true
        val paramTypes = func.params.map { scope.data[it.name] }
        val allParamsTyped = paramTypes.all { it != null }
        resolveAtom(func.body, scope)
        val bodyType = func.body.type ?: inferBodyTypeFromMatch(func.body)
            ?: if (allParamsTyped) null else inferBodyType(func.body)
        if (bodyType != null) {
            func.body.type = bodyType
            func.arrowType = ArrowType(paramTypes.map { it ?: GroundedType.ATOM } + bodyType)
        }
        val done = allParamsTyped || bodyType != null
        if (done) addResolvedFunction(owner, func)
        return done
    }

    private fun resolveSource(source: ParsedSource) {
        val self = source.getJvmClassName()
        val schedule = importSchedule(source)
        symbols.gatedModules = schedule.values.mapTo(mutableSetOf()) { it.second }
        try {
            source.code.forEach {
                when (it) {
                    is FunctionDefinition -> {
                        // A `!`-run sees only what was imported into `&self` before it; an
                        // ordinary function keeps the unbounded view.
                        symbols.visibleOwners = runOrdinal(it.name)
                            ?.let { n -> visibleOwnersAt(self, schedule, n) }
                        resolveFunctionDefinition(self, it)
                    }

                    else -> TODO("it=$it")
                }
            }
        } finally {
            symbols.visibleOwners = null
            symbols.gatedModules = emptySet()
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
            if (body.headName() != Visibility.IMPORT) return@forEach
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
        if (functionDefinition.returnType == GroundedType.INT) narrowResultLiterals(functionDefinition.body)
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
        symbols.definedFunctions[functionDefinition.name] = SymbolDef(owner, functionDefinition)
    }

    /** Atom and Any are the dynamic top: anything is assignable to them (primitives are boxed). */
    private fun Atom.isDynamicTop(): Boolean = this == GroundedType.ANY || this == GroundedType.ATOM

    private fun Atom.isNumericKind(): Boolean =
        this == GroundedType.INT || this == GroundedType.LONG || this == GroundedType.DOUBLE

    private fun isAssignableFrom(left: Atom, right: Atom): Boolean =
        left.isDynamicTop() || left == right ||
            // An int widens to a long.
            (left == GroundedType.LONG && right == GroundedType.INT) ||
            // Every number is a `Number`, whatever its kind; a dynamic value is checked where it is used.
            (left == GroundedType.NUMBER &&
                (right == GroundedType.INT || right == GroundedType.LONG || right == GroundedType.DOUBLE ||
                    right == GroundedType.ANY))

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
                        if (suggestedType == GroundedType.EXPRESSION) {
                            // A meta-type is checked where the value arrives, not inferred: an untyped
                            // parameter stays `Atom`, and a value is a BadArgType ([badExpressionArgument]).
                        } else if (atom.type == GroundedType.ATOM) {
                            atom.type = suggestedType
                            scope.data[atom.name] = suggestedType
                        } else if (atom.type == GroundedType.LONG && suggestedType == GroundedType.INT) {
                            // A long where a declared `Int` takes it: narrowed at that use, as Java does.
                        } else if (atom.type == GroundedType.NUMBER && suggestedType.isNumericKind()) {
                            // A number of unknown kind where a known kind is required: this use is
                            // unwrapped to it (the parameter kind by caller, step 1c, removes these).
                            atom.type = suggestedType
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
                narrowIntegerLiteral(atom, suggestedType)
                if (suggestedType != null && suggestedType != GroundedType.EXPRESSION &&
                    !isAssignableFrom(suggestedType, atom.type!!)
                ) {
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
                resolveAtom(atom.body, scope.join(atom))
            }

            is Symbol -> {
                if (atom.name == Predefined.SELF) {
                    return
                }
                // A `Number` slot takes an untyped symbol too: `(inc foo)` answers `(+ foo 1)`.
                if (suggestedType == GroundedType.ATOM || suggestedType == GroundedType.ANY ||
                    suggestedType == GroundedType.NUMBER
                ) {
                    atom.type = GroundedType.ATOM
                    return
                }
                val def = definedFunctions[atom.name]
                if (def == null) {
                    // Without a suggested type this is a plain symbol constant (T, F).
                    // A builtin's name where a function is expected — `(apply not False)` — is
                    // data here, applied later by variable-head dispatch.
                    if (suggestedType is ArrowType && symbols.isBuiltinName(atom.name)) {
                        atom.type = GroundedType.ATOM
                        return
                    }
                    // An `Expression` slot takes any symbol as it is (`(next foo)`).
                    if (suggestedType != null && suggestedType != GroundedType.EXPRESSION) {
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
                if (declared != null && suggestedType != declared) {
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
                nodesToReplace[atom] = wrapper
            }

            is Match -> {
                atom.branches.forEach { branch ->
                    branch.cond?.let(::markClausePatternTests)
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

    /**
     * The `(Error <call> (BadArgType <pos> Expression <type>))` a call to a user function answers
     * when a value that is never an expression — a number, string or Bool, literal or typed so —
     * reaches an `Expression` parameter, as the reference answers it; null otherwise. A call in
     * that slot is fine: the parameter holds the term. A value known only at run time is checked
     * there (`TypeChecks.expressionArgument`).
     */
    private fun badExpressionArgument(call: Expression, arrowType: ArrowType, scope: Scope): Atom? {
        val name = (call.atoms[0] as Symbol).name
        if (definedFunctions[name] == null) return null
        call.arguments().forEachIndexed { i, arg ->
            if (arrowType.types[i] != GroundedType.EXPRESSION || arg is Expression) return@forEachIndexed
            val actual = when {
                arg is Symbol && (arg.name == "True" || arg.name == "False") -> "Bool"
                arg.type == GroundedType.INT || arg.type == GroundedType.LONG || arg.type == GroundedType.DOUBLE ||
                    arg.type == GroundedType.NUMBER -> "Number"
                arg.type == GroundedType.STRING -> "String"
                arg.type == GroundedType.BOOLEAN -> "Bool"
                else -> return@forEachIndexed
            }
            val error = Expression(
                Symbol("Error"), Expression(call.atoms, position = call.position),
                Expression(Symbol("BadArgType"), Grounded(i + 1), Symbol("Expression"), Symbol(actual)),
                position = call.position,
            )
            return Expression(PredefinedAtoms.QUOTE, error, position = call.position).also { resolveAtom(it, scope) }
        }
        return null
    }

    private fun applyPostResolveRewriters(source: ParsedSource): ParsedSource {
        val rewriter = CompositeRewriter()
        rewriter.add { ReplaceNodesRewriter(nodesToReplace) }
        rewriter.add { MarkMultivaluedFunctionsRewriter(functions, ::isMultivaluedApplication) }
        rewriter.add { LowerAssertExpressionsRewriter() }
        rewriter.add { QuotePureSymbolicBodiesRewriter() }
        rewriter.add { CanonicalFormRewriter(this) }
        return rewriter.rewrite(source)
    }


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
            resolveAsData(expression, scope)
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
                    resolveAsData(expression, scope)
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
                    badExpressionArgument(expression, arrowType, scope)?.let { nodesToReplace[expression] = it }
                    // `(match SPACE (quote PATTERN) …)`: the pattern gets a pre-built index.
                    if (atom.name == "match" && expression.arguments().size >= 2) {
                        val pattern = (expression.arguments()[1] as? Expression)?.arguments()?.get(0)
                        if (pattern is Expression) matchPatterns.add(pattern)
                    }
                } else {
                    // A name not yet visible here (its module is imported further down) loses
                    // the `.resolved` and type an earlier round — run before `__main` was split
                    // into ordinals — stamped on it. An unresolved application is data: ATOM.
                    if (symbols.isShadowedByVisibility(atom.name)) {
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
                            resolveAsData(expression, scope)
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
                    if (expression in clausePatternTests) {
                        // A clause's pattern, matched structurally: the parameter is a term and
                        // the pattern is data — `(g $x)` there is not a call of `g`.
                        typeAsTerm(lhs as Variable, scope)
                        resolveAsPattern(rhs, scope)
                        expression.type = GroundedType.BOOLEAN
                    } else {
                        resolveAtom(lhs, scope)
                        resolveAtom(rhs, scope)
                        narrowLiteralToSibling(lhs, rhs)
                        // A numeric-vs-String mismatch is stamped ATOM, so codegen emits the
                        // `(Error …)` atom instead of a Bool comparison.
                        if (hasGroundedComparisonTypeError(lhs, rhs)) {
                            expression.type = GroundedType.ATOM
                        } else {
                            propagateComparisonOperandType(lhs, rhs, scope)
                            expression.type = GroundedType.BOOLEAN
                        }
                    }
                }

                Predefined.COND_LT,
                Predefined.COND_GT,
                Predefined.COND_LE,
                Predefined.COND_GE -> {
                    val (_, lhs, rhs) = expression.atoms
                    resolveAtom(lhs, scope)
                    resolveAtom(rhs, scope)
                    narrowLiteralToSibling(lhs, rhs)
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
                    resolveArguments(expression, scope)
                    val operands = expression.arguments()
                    if (hasGroundedArithmeticTypeError(operands) ||
                        hasUnreducibleArithmeticOperand(operands, scope)
                    ) {
                        expression.type = GroundedType.ATOM
                    } else {
                        inferArithmeticOperandTypes(atom.value, operands, scope)
                        expression.type = widestNumericType(operands)
                    }
                }

                Predefined.DIVIDE -> {
                    resolveArguments(expression, scope)
                    // Two integers divide as integers, truncating, as in the reference: `(/ 7 2)`
                    // is 3. A float makes it a float division; over a number of unknown kind the
                    // runtime decides.
                    val operands = expression.arguments()
                    if (hasGroundedArithmeticTypeError(operands) || hasUnreducibleArithmeticOperand(operands, scope)) {
                        expression.type = GroundedType.ATOM
                    } else {
                        inferArithmeticOperandTypes(atom.value, operands, scope)
                        expression.type = widestNumericType(operands)
                    }
                }

                Predefined.DIV, Predefined.MOD -> {
                    resolveArguments(expression, scope)
                    inferArithmeticOperandTypes(atom.value, expression.arguments(), scope)
                    // `div` is integer division; `%`/`mod` is a remainder in the operands' kind:
                    // `(% 7.5 2)` is 1.5, as the reference answers.
                    val widest = widestNumericType(expression.arguments())
                    expression.type =
                        if (widest == GroundedType.DOUBLE && atom.value == Predefined.DIV) GroundedType.LONG else widest
                }

                Predefined.RUN_SEQ -> {
                    resolveArguments(expression, scope)
                    expression.type = expression.atoms.last().type
                    scope.functionDefinition.arrowType = expression.type?.let {
                        ArrowType(listOf(it))
                    }
                }

                Predefined.NOT, Predefined.AND, Predefined.OR, Predefined.XOR -> {
                    resolveArguments(expression, scope)
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.SEQ -> {
                    expression.type = resolveList(expression, scope)
                }

                Predefined.MAP_ -> {
                    resolveArguments(expression, scope)
                    val lambda = expression.arguments()[0] as Lambda
                    val bodyType = lambda.body.type ?: GroundedType.ATOM
                    // A Unit body — `(map? (\ _x (println _x)) (pick))` — must still return a
                    // reference for the `JettaFunction` SAM (codegen leaves a null placeholder
                    // after a void call), so its return is retyped ANY.
                    val elementType = if (bodyType == GroundedType.UNIT) GroundedType.ANY else bodyType
                    // The lift typed the return provisionally, as the bag's element type. A body
                    // answering a reference widens it — `(println! $v)` over an Int bag is an Atom;
                    // a primitive one leaves it, so a bag keeps its elements' representation.
                    val values = setOf(GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE, GroundedType.BOOLEAN, GroundedType.STRING)
                    if (lambda.arrowType?.types?.last() in values && elementType !in values) {
                        lambda.arrowType = ArrowType(lambda.arrowType!!.types.dropLast(1) + elementType)
                    }
                    expression.type = SeqType(elementType, lambda.body.position)
                    expression.resolved = mapSymbol
                }

                Predefined.FLAT_MAP_ -> {
                    resolveArguments(expression, scope)
                    val lambda = expression.arguments()[0] as Lambda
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
                    resolveAsData(expression, scope)
                }

                else -> TODO("atom=$atom")
            }

            is Variable -> {
                resolveAtom(atom, scope)
                resolveArguments(expression, scope)
            }

            is Lambda -> {
                // Inline lambda application `((\ ($x …) body) arg …)`, a desugared `let`:
                // argument types flow onto the parameters, then the body is resolved; the
                // application has the body's type (possibly a SeqType).
                resolveArguments(expression, scope)
                val args = expression.arguments()
                if (atom.params.size == args.size) {
                    val paramTypes = atom.params.mapIndexed { index, param ->
                        // A number follows its argument, whose kind a later round may widen
                        // (an untyped caller's parameter, see [refineParameterKindsByCallers]).
                        param.type?.takeUnless { it.isNumberKind() && args[index].type.isNumberKind() }
                            ?: args[index].type?.let { argType ->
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

    private fun resolveArguments(expression: Expression, scope: Scope) =
        expression.arguments().forEach { resolveAtom(it, scope) }

    /** Records the structural pattern tests among the conjuncts of a clause [cond] (`mkCond`). */
    private fun markClausePatternTests(cond: Expression) {
        when (cond.atoms.firstOrNull().operatorName()) {
            Predefined.AND -> cond.atoms.drop(1).forEach { (it as? Expression)?.let(::markClausePatternTests) }
            Predefined.COND_EQ -> if (cond.atoms.size == 3 && comparesToPattern(cond.atoms[1], cond.atoms[2])) {
                clausePatternTests += cond
            }
        }
    }

    /** A clause pattern as data: every sub-term typed Atom (a literal keeps its type), no call resolved. */
    private fun resolveAsPattern(atom: Atom, scope: Scope) {
        when (atom) {
            is Expression -> {
                atom.resolved = null
                atom.type = GroundedType.ATOM
                atom.atoms.forEach { resolveAsPattern(it, scope) }
            }
            is Grounded<*> -> resolveAtom(atom, scope)
            else -> atom.type = GroundedType.ATOM
        }
    }

    /** An application left inert: typed Atom, its arguments still resolved. */
    private fun resolveAsData(expression: Expression, scope: Scope) {
        expression.type = GroundedType.ATOM
        resolveArguments(expression, scope)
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

    fun resolve(name: String): ResolvedSymbol? = symbols.resolve(name)

    /** Resolve a call head knowing how many arguments the call site passes; see [SymbolTable.resolve]. */
    fun resolve(name: String, arity: Int): ResolvedSymbol? = symbols.resolve(name, arity)

    /**
     * Whether applying [name] to [arity] arguments answers a result BAG: the one valuedness
     * question, asked per function by [MarkMultivaluedFunctionsRewriter] and per call by
     * [CanonicalFormRewriter]. A user rule shadowed by a builtin is absent (every call links to
     * the builtin); a name applied at another arity than it declares is data; a name several
     * visible modules define answers the union of their rules.
     */
    fun isMultivaluedApplication(name: String, arity: Int): Boolean {
        val def = definedFunctions[name]?.takeUnless { it.shadowedByRuntime }
        val defArity = def?.func?.params?.size ?: def?.arity
        if (def != null && (defArity == null || defArity == arity) && def.multivalued) return true
        val resolved = resolve(name, arity) ?: return false
        return resolved.isMultiValued && resolved.arrowType().types.size - 1 == arity
    }

    /** Argument positions of [name] that take the unreduced term; see [JvmMethod.inertAtomParams]. */
    fun inertParamsOf(name: String?): Set<Int> =
        name?.let { resolve(it)?.jvmMethod?.inertAtomParams }.orEmpty()

    /**
     * Whether a runtime builtin takes over a definition of [name] with [arity] parameters — the
     * rule [markDefinitionsShadowedByRuntime] applies once the definition exists.
     */
    fun isShadowedByRuntime(name: String, arity: Int): Boolean =
        symbols.systemFunction(name)?.let { builtinArity(it) == arity } == true

    /** Argument positions of [name] that take the term in the reference; see [JvmMethod.termParams]. */
    fun termParamsOf(name: String?): Set<Int> =
        name?.let { resolve(it)?.jvmMethod }?.let { it.inertAtomParams + it.termParams }.orEmpty()

    private object Visibility {
        const val SELF = "&self"
        const val IMPORT = "import!"
        const val RUN_PREFIX = "${FunctionRewriter.MAIN}_"
    }
}
