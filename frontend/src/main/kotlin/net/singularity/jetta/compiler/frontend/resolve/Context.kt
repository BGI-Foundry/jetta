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
    // DURABLE symbol tables — the resolved output of AOT, shared (copy-on-write) by
    // [fork]. Default fresh for a top-level compile.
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
    // TRANSIENT working state — what "comes out of a resolve/match pass". Always fresh
    // (never shared by [fork]): each eval gets its own.
    private val unresolvedElements = mutableMapOf<Int, AtomWithTypeInfo>()
    private val nodesToReplace = mutableMapOf<Atom, Atom>()
    private var main: FunctionDefinition? = null
    private var typeInferenceDone = false
    private val mapSymbol = mapImpl?.let { ResolvedSymbol(it, null, false) }
    private val flatMapSymbol = flatMapImpl?.let { ResolvedSymbol(it, null, false) }
    private val matchPatterns = mutableSetOf<Expression>()

    /**
     * Fork this resolved environment for JIT-eval (same-JVM). The durable symbol
     * tables are shared copy-on-write via [OverlayMap] — the fork's synthetic
     * `__evalN` lands in its own local layer and never pollutes the AOT tables, and
     * concurrent/repeated evals stay independent. Transient working state and the
     * space start fresh: [forkSpace] is a throwaway because FunctionRewriter writes the
     * synthetic `(= (__evalN) …)` rule back into it (it must never be the caller's
     * space), and [forkMessageCollector] isolates eval diagnostics.
     *
     * Because `resolvedFunctions` carries each program function's owner class, eval'd
     * code that calls a user function resolves to an `INVOKESTATIC` against the
     * already-compiled class — it LINKS, it does not recompile the rule body.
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
        typeInferenceDone = false
    }

    fun clearMessages() {
        messageCollector.clear()
    }

    /**
     * A function this context can resolve a call to. Two flavours, and the type says which:
     *  - being COMPILED here — [func] is its definition, body included;
     *  - LINKED from an already-compiled module's `.jctx` interface — [linked] is that entry and
     *    [func] is null, because there IS no body on this side of the compile.
     *
     * Everything a call site needs is available either way and should be read through the
     * accessors below rather than off [func], which is null exactly when there is nothing to
     * analyse. The nullability is the point: a pass that wants a BODY cannot silently get a
     * plausible-looking stub, it has to say what a linked module means for it.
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
         * The parameter variables to bind when this function's NAME is used as a value and has to
         * eta-expand into `(\ params (f params))`. A linked module has no parameter list to reuse,
         * so one is synthesized from the arity — these are fresh binders, and the lambda that gets
         * built is the only thing that ever reads them.
         */
        fun parameterVariables(): List<Variable> =
            func?.params ?: List(arity ?: 0) { Variable("p$it") }
    }

    /**
     * The module INTERFACE for everything resolved in this context, serialized to `<program>.jctx`
     * at compile time. It carries more than a linker table because it has two readers:
     *  - the RUNTIME (`JettaProgram.init` → `JettaLinkRegistry`) reads the first four columns to
     *    resolve `($f x)` when `$f` names a user function, so an AOT run links against the compiled
     *    method instead of leaving the application inert;
     *  - the COMPILER reads the whole entry when it IMPORTS an ALREADY-COMPILED module, so a call
     *    into it resolves without re-parsing and re-resolving that module's source. That needs the
     *    declared MeTTa type and the `Atom`-parameter flavours on top of the JVM descriptor — see
     *    [ModuleInterfaceEntry].
     * Either way the table is the AOT-computed symbol table; recomputing it at load time is
     * exactly the redundant work the partial-eval architecture exists to kill.
     *
     * Context-global (owner disambiguates), so every program's `.jctx` carries the full set.
     * Skips synthetic entries (`__eval*`, `__main*`) and `main`, and any function that never got
     * an arrow type (no JVM descriptor to link against).
     *
     * Also skips a definition SHADOWED BY A BUILTIN, for the reason its marker already gives:
     * codegen emits no method for it, because no call site can link to it. Advertising it anyway
     * described 16 of hyperon `stdlib.metta`'s 57 entries — `id`, `car-atom`, `collapse`,
     * `assertEqual`, … — as methods of a class that does not have them. The runtime got away with
     * it (`JettaLinkRegistry` catches the failed `findStatic` and drops the entry), but a compiler
     * READING this table to link a call into an already-compiled module would emit an
     * `INVOKESTATIC` to a method that is not there.
     */
    fun linkerTable(): List<ModuleInterfaceEntry> =
        resolvedFunctions.entries
            .filter { (name, def) ->
                !name.startsWith("__") && name != "main" && def.arrowType != null &&
                        !def.shadowedByRuntime
            }
            .map { (name, def) ->
                // A linked module's entry is already an interface entry: pass it through rather
                // than rebuild it, so the program's table says exactly what that module's own
                // table said and a call linked through either one behaves identically.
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
        // A linked module's interface already carries the answer, computed when THAT module was
        // compiled and with the body analysis below applied to a body this compile cannot see.
        linked?.let { return it.toJvmMethod() }
        val func = func!!
        // A parameter the source declares literally `Atom` is hyperon's meta-type annotation. Only a
        // builtin could say so before — `inertAtomParams` was reachable only from
        // `registerExternals` — so a user function could not take a template, and the reference
        // stdlib's `filter-atom` had its `(> $v 1)` reduced at the call site over a free variable.
        //
        // Which flavour it maps to depends on whether the argument can still be needed as a VALUE.
        // Holding every such argument unconditionally is what hyperon does and what JeTTa cannot
        // yet afford: hyperon keeps reducing a function's RESULT, so an unreduced term handed on
        // is merely deferred work, while JeTTa returns its result as it stands — `(ift True
        // (add-atom &kb (Green $x)))` would never perform the write (e1_kb_write).
        //
        // But that only bites when the parameter REACHES the result. When it does not — it is
        // consumed by the clause guards alone, as in `(: eqa (-> Atom Atom Type))` with
        // `(= (eqa $x $x) T)`, which compiles to `(match ((== $var0 $var1) => T))` — no reduced
        // value of it is ever returned, so holding the term is both what hyperon does and free of
        // the re-reduction debt. Deciding per parameter rather than per function keeps
        // `(: f (-> Atom Atom …))` precise when one of its arguments escapes and the other does not.
        val declared = func.declaredAtomParams
        val escaping = if (declared.isEmpty()) emptySet() else resultVariableNames(func.body)
        val destructured = if (declared.isEmpty()) emptySet() else destructuredParamIndices(func.body)
        val held = declared.filterTo(mutableSetOf()) {
            func.params.getOrNull(it)?.name !in escaping && it !in destructured
        }
        // …and a parameter whose value uses the rewriter has already wrapped in `(__force …)` is
        // held whatever it reaches: the body evaluates it where it needs it, hyperon's way.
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
     * The variable names that can appear in what [atom] EVALUATES TO, as opposed to those it
     * merely inspects on the way. A `Match` branch's `cond` is a guard — `(== $var0 $var1)`
     * decides which branch runs and contributes nothing to its value — so only branch bodies are
     * followed. Everything else contributes every variable it holds.
     *
     * Conservative in the direction that preserves today's behaviour: a shape whose result
     * positions are not obvious (a `Lambda` — its body may be returned, applied, or captured)
     * reports ALL of its variables, which keeps the parameter on the existing reduce-the-argument
     * path.
     */
    private fun resultVariableNames(atom: Atom): Set<String> = when (atom) {
        is Variable -> setOf(atom.name)
        is Match -> atom.branches.flatMapTo(mutableSetOf()) { resultVariableNames(it.body) }
        is Expression -> atom.atoms.flatMapTo(mutableSetOf()) { resultVariableNames(it) }
        is Lambda -> allVariableNames(atom.body)
        else -> emptySet()
    }

    /**
     * Indices of the parameters some clause takes APART. A destructured parameter escapes to the
     * result through its pieces rather than by name — `(= (ev (Plus $a $b)) (+ (ev $a) (ev $b)))`
     * compiles to a guard over `$var0` plus `DestructureBinding($a <- $var0[1])`, so `$var0`
     * itself appears nowhere in the branch body while its parts carry the whole computation.
     * Reading only [resultVariableNames] would call such a parameter unused and hold the
     * argument as a term, which silently stops `(ev (d (Mul x x) x))` from evaluating anything.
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
     * Register a module compiled EARLIER, from its `.jctx` interface: each entry becomes a
     * function whose calls link against the class the entry names. None of that module's source
     * is parsed, resolved or generated here — that is the whole point of the artifact.
     *
     * The entries land in the same three tables a source module's functions land in, so every
     * downstream consumer sees a linked module exactly as it sees a compiled-here one: call
     * resolution ([resolve]), the multi-owner union ([visibleAlternativeOwners] — which is what
     * makes a user rule ADD to an imported one, the way the reference interpreter answers both
     * `99` and `42` for a redefined `id`), the multivalued lift, and the linker table this very
     * artifact is written from.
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

            // The literal's own type, recorded on the atom. A `Boolean` literal reached the TODO
            // here (`(apply not False)` in an operator-typed argument slot), and the result was
            // computed and dropped anyway.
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
                                    // A literal whose type doesn't match the param type
                                    // (an Int reaching a still-Atom param mid-inference,
                                    // or a genuine mismatch) is left for the authoritative
                                    // resolve pass to box or report via
                                    // IncompatibleTypesMessage — this heuristic pass must
                                    // not crash on it.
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
                    // Propagate a known side's type to an unknown side. This is how
                    // `(== $v 5)` infers `$v: Int` — the standard symmetry trick.
                    // Order-comparison operators (<, >, ≤, ≥) only need a Number-ish
                    // type but the side-propagation logic is the same.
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
                // Inline lambda application `((\ params body) args)` — common
                // shape after `let` desugaring. Type is the lambda's declared
                // return type when known, otherwise ATOM. Recurse into args
                // so their types are inferred too.
                expression.atoms.drop(1).forEach { inferType(it, scope) }
                expression.type = atom.returnType ?: GroundedType.ATOM
            }

            is Expression -> {
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Grounded<*> -> {
                // A LITERAL-headed expression — `(1 2 $d)` — is a data tuple, not an
                // application: no value is callable, and a non-callable head is inert data by
                // the same policy that makes an unresolved Symbol head data. Infer the
                // elements' types (a nested call inside the tuple still needs them) and type
                // the tuple itself ATOM, exactly as the expression-headed arm above does.
                // Used to be a `TODO`, which crashed the whole compile on a shape the parser
                // accepts and the runtime handles.
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Variable -> {
                // Variable-headed application — `($f x y)` in higher-order code.
                // The variable's own ArrowType (if any) determines the result type;
                // otherwise treat the call as inert/ATOM. JIT-eval dispatcher
                // ([net.singularity.jetta.runtime.functions.JettaCallSite]) handles
                // it at runtime.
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
        typeInferenceDone = true
    }

    private fun refineFunctionArrowTypes(): Boolean {
        var changed = false
        resolvedFunctions.toList().forEach { (_, def) ->
            // Nothing to refine for a module linked from its artifact: its type was settled when
            // that module was compiled, and there is no body here to collect a better one from.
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

            // 2. Lift an ATOM/ANY return type to the resolved body type. An untyped
            //    `fib` resolves its body (`if`) to Int, but the arrow's return was
            //    frozen at Any on the first pass (it is only ever *set*, never
            //    refined). Codegen would then emit `ireturn` of a primitive against
            //    an Object descriptor → VerifyError. Only widen the dynamic top
            //    (Atom/Any) toward a concrete grounded type, never a SeqType (the
            //    multivalued List contract owns that), so this is monotonic and the
            //    enclosing fixpoint converges.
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
     * Arithmetic operands are numeric, so pin any still-untyped variable operand
     * to a numeric type. This is the mechanism that lets an untyped `(+ $x $x)`
     * infer `$x: Int` — the same symmetry the comparison operators already use to
     * type `(== $v 5)`. `+ - *` are Int unless a sibling operand is Double (float
     * contagion); `div`/`mod` are integer-only. Writing both the operand's own
     * `.type` and `scope.data` lets sibling occurrences resolve immediately and
     * lets [refineFunctionArrowTypes] lift the type onto the function's parameter.
     * Only genuinely untyped (null) operands are touched, never a concrete type.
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
     * D2.2 (tier i): a grounded arithmetic op applied to a concrete non-numeric operand is an
     * eval-time type error (hyperon yields `(Error <expr> (BadArgType <pos> Number <actual>))`).
     * When an operand's type is a known non-numeric grounded scalar (today `String`), stamp the
     * node `ATOM` and return true — this routes codegen away from the inline `IADD`/`DADD` fast
     * path onto its ATOM branch, where `FunctionEmitter` emits the `(Error …)` atom for THIS
     * node instance (identity-precise — a structurally-identical `(+ …)` inside quoted expected
     * data is emitted verbatim, not turned into an error). Numeric operands (Int/Long/Double) and
     * gradual ones (`Atom`/`%Undefined%`/a bound `Variable`) are left on the normal path.
     */
    private fun hasGroundedArithmeticTypeError(operands: List<Atom>): Boolean =
        operands.any { it.type == GroundedType.STRING }

    /**
     * A grounded arithmetic op computes over numbers, so a bare [Symbol] operand — `(+ ln 2)`,
     * where `ln` is an ordinary symbol rather than a grounded function — is neither a number nor
     * something that reduces to one. hyperon leaves the whole application UNREDUCED (c1:
     * `(> 4 (+ ln 2))` → `(> 4 (+ ln 2))`), so stamp the node `ATOM` and let codegen take its
     * inert branch and quote the expression. Without this the operand reached `IADD` and tripped
     * `FunctionEmitter.type`'s `TODO` — a bare Symbol has no JVM type, so arithmetic codegen
     * could never have handled one. Variables (pinned numeric by [inferArithmeticOperandTypes]),
     * nested calls and grounded numbers are untouched.
     */
    private fun hasUnreducibleArithmeticOperand(operands: List<Atom>, scope: Scope): Boolean =
        operands.any { it is Symbol || isFreeRunVariable(it, scope) }

    /**
     * A variable with no binder at all: it occurs in a top-level `!`-run, whose generated `__main_N`
     * has no parameters and no match pattern, and it is not in scope. c1 expects
     * `(> 4 (+ $x 2))` back unreduced for exactly this reason.
     *
     * Restricted to run functions on purpose. Inside an ordinary function an untyped variable is a
     * parameter or a destructured match binding — [inferArithmeticOperandTypes] must keep pinning
     * those to a numeric type (that is what lets an untyped `(+ $x $x)` compile at all), and a
     * destructured binding is not in `scope.data` before it is pinned, so "absent from scope" alone
     * would wrongly condemn `subsum`'s `(* $x $b)`.
     */
    private fun isFreeRunVariable(atom: Atom, scope: Scope): Boolean =
        atom is Variable && scope[atom.name] == null &&
            (scope.functionDefinition as? FunctionDefinition)
                ?.name?.startsWith(FunctionRewriter.MAIN) == true

    /**
     * An arithmetic form that cannot be computed because an operand is a plain symbol — `(+ ln 2)`,
     * the node [hasUnreducibleArithmeticOperand] stamps `ATOM`. An enclosing order comparison then
     * has no Bool value either and must stay inert as a whole: c1 expects `(> 4 (+ ln 2))` back
     * unchanged. Tested STRUCTURALLY, not by the `ATOM` type, because many legitimately comparable
     * operands are Atom-typed at compile time (an untyped function's result, an `Atom` parameter
     * holding a grounded number) and those must keep compiling to a real comparison.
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
     * D2.4 (increment 1): `==`/`!=` are grounded `(-> $t $t Bool)`, so both operands must
     * share a type. Detect a statically-known numeric-vs-`String` mismatch — the one
     * concretely-decidable grounded case — which hyperon reports as
     * `(Error <expr> (BadArgType <pos> Number String))`. Scoped narrowly on purpose: two
     * numbers, two Strings, or any operand whose type is gradual (`Atom`/`Any`/`%Undefined%`/a
     * bound `Variable`) or a reference (Symbol, structural expression) is NOT flagged here —
     * those stay on the Bool/structural path. Custom-typed operand mismatches are increment 2.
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
     * Infer a function's return type from the result-position types in its body,
     * unifying the branches of an `if`/Match. A *self-recursive* call whose type is
     * still the unrefined dynamic top (Atom/Any/null) contributes no information —
     * this is a least-fixpoint from bottom, so a tail-recursive body such as gcd's
     * `(if (== $b 0) $a (gcd $b (mod $a $b)))` yields Int (from the base case)
     * rather than collapsing to Any when unified with the recursive call's
     * provisional Atom. A *genuinely* Atom leaf (a Symbol, or a call to some other
     * Atom-returning function) is kept, so heterogeneous functions still type as
     * Atom. Returns the plain body type when no branch is informative.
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
     * A comparison forces both operands to a common type. When one side is a
     * concrete grounded type and the other is a still-untyped variable, pin the
     * variable — this is how `(== $m 0)` infers `$m: Int`, mirroring the symmetry
     * the [inferType] pass already performs and complementing the arithmetic
     * operand inference so a parameter used only in comparisons still gets a
     * concrete type. Only a genuinely untyped (null) variable is touched — an Atom
     * operand (e.g. a symbol or a destructured pattern var) is left alone so the
     * comparison-over-Atom codegen path is preserved, and a symbolic comparison
     * such as `(== $x Foo)` (concrete side is Atom) propagates nothing.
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
     * Validate executable top-level runtime entrypoints after resolution.
     *
     * This pass is intentionally conservative:
     * - it checks only generated executable entrypoints (`__main` and `__main_*`)
     * - it reports unresolved symbol-head expressions only when they are used in
     *   executable position
     * - it does not attempt to reject symbolic/data-heavy user-defined functions yet
     *
     * The goal is to improve diagnostics for broken top-level `!expr` programs
     * without over-constraining MeTTa-style symbolic code.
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
        when (special.value) {
            Predefined.QUOTE -> {
                // Quoted content is data, not executable code.
            }

            Predefined.IF,
            Predefined.COND_EQ,
            Predefined.COND_NEQ,
            Predefined.COND_LT,
            Predefined.COND_GT,
            Predefined.COND_LE,
            Predefined.COND_GE,
            Predefined.TIMES,
            Predefined.MINUS,
            Predefined.PLUS,
            Predefined.DIVIDE,
            Predefined.DIV,
            Predefined.MOD,
            Predefined.RUN_SEQ,
            Predefined.NOT,
            Predefined.AND,
            Predefined.OR,
            Predefined.XOR,
            Predefined.SEQ,
            Predefined.MAP_,
            Predefined.FLAT_MAP_ -> {
                expression.arguments().forEach { validateExecutableAtom(it) }
            }

            else -> {
                expression.arguments().forEach { validateExecutableAtom(it) }
            }
        }
    }

    /**
     * Rewrites generated `__main` into a codegen-friendly form by extracting each
     * run step from the top-level `run-seq` body into a separate synthetic helper
     * function and replacing the original step with a call to that helper.
     *
     * This transformation is purely operational:
     * - it does not decide which expressions belong to space
     * - it does not change top-level MeTTa semantics
     * - it preserves run order and final result semantics
     *
     * After top-level semantics were split in the rewriter, `__main` contains only
     * executable top-level `!expr` forms. This method exists only to simplify later
     * frontend/backend stages that work better when each main step is represented as
     * an ordinary function call.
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
        // Refine ATOM params and ATOM/ANY return types from resolved body types,
        // re-resolving between rounds so a refined return type propagates to the
        // (recursive) call sites that consume it — which in turn can make another
        // body/param type concrete. Refinement only widens the dynamic top toward a
        // concrete type, so it is monotonic and converges; the bound is a safety net.
        var round = 0
        do {
            val changed = refineFunctionArrowTypes()
            resolveSource(source)
            round++
        } while (changed && round < 16)
        val normalizedMain = normalizeMainForCodegen(source)
        // Annotate BEFORE the post-resolve rewriters: both the multivalued marking and the
        // multivalued LIFT read a name's user `=` definition, and a shadowed one has to be
        // invisible to them for the same reason codegen skips it — the call links to the builtin.
        // The warning is emitted separately, further down, because `messageCollector.clear()`
        // below would otherwise swallow it.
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
     * A `=` rule whose name JeTTa grounds natively can never be reached as a CALL: [resolve]
     * consults [systemFunctions] first, so every call site — in this module and in any importer —
     * links to the builtin. Compiling a method for it anyway is dead code that can still fail
     * verification, and verification is never local: one bad method takes the whole class with it.
     *
     * The reference `stdlib.metta` redefines a dozen such names on top of hyperon's Rust primitives
     * (`cdr-atom`, `car-atom`, `case`, `collapse`, `empty`, `quote`, `nop`, `assertEqual`, `help!`,
     * …), and one of them cannot be represented at all: `help!` is written there at two arities,
     * which merge into a single method whose body loads a parameter its descriptor does not declare.
     *
     * Marking them is not new policy — the resolver has always preferred the builtin, so no call
     * site changes meaning. The rule itself still reaches the SPACE as an ordinary `(= …)` atom, so
     * the reflective path (`match &self (= …)`, runtime dispatch) sees exactly what it saw before.
     * Only the unreachable JVM method disappears. Reported as a WARNING, because a user who writes
     * such a rule expecting it to be called deserves to know it will not be.
     */
    private fun markDefinitionsShadowedByRuntime(source: ParsedSource) {
        source.code.filterIsInstance<FunctionDefinition>().forEach { def ->
            if (def.isShadowedByRuntime()) return@forEach
            val builtin = systemFunctions[def.name] ?: return@forEach
            // Shadowing is per NAME AND ARITY, not per name. A builtin can only swallow a call
            // it could actually serve: `(= (div $x $y $accum) …)` is a three-argument rule and
            // the grounded `div` takes two, so the rule is reachable and must be compiled.
            // hyperon agrees — `he_minimalmetta.metta` defines exactly that `div/3` on top of
            // the grounded `div/2` and calls it. Marking it shadowed left `(div 350000 5 0)`
            // inert with no method and no diagnostic.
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
     * The warning for [markDefinitionsShadowedByRuntime], reported separately because the
     * annotation has to be in place before the post-resolve rewriters run while the message must
     * survive the `messageCollector.clear()` between them.
     */
    private fun reportDefinitionsShadowedByRuntime(source: ParsedSource) {
        source.code.filterIsInstance<FunctionDefinition>()
            .filter { it.isShadowedByRuntime() }
            .forEach { messageCollector.add(ShadowedByBuiltinMessage(it.name, it.position)) }
    }

    /**
     * After type inference has converged and the post-resolve rewriters have run, any
     * user function still lacking an arrowType has a body whose type could not be
     * inferred: a bare-variable identity body (`(= (I $x) $x)`) or a body headed by an
     * unresolved symbol (`(= (hide $x) (empty))`). In MeTTa these are ordinary rewrite
     * rules — `(I 5)` and `(hide …)` must still reduce — so default their signature to
     * Atom and register them. Without this the final [resolveSource] below leaves such
     * calls inert: `resolve(name)` returns null, the call gets no `.resolved`, and
     * codegen quotes it as data (so an argument's applicative side effects are lost).
     * [defaultUntypedToAtom] fabricates the same arrowType for the method body later, but
     * it runs *after* call-site resolution — too late to turn the call into an
     * INVOKESTATIC. Only `=`-rule heads reach here as FunctionDefinitions (plain data
     * facts are space atoms, never functions), so genuine data constructors are untouched.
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
                // Symmetric with the Lambda branch below: when the earlier
                // inference passes left arrowType null (e.g. identity-style
                // `(= (I $x) $x)` has no constraint that pins a non-Atom
                // type), aggregate it from the now-defaulted params and body.
                // Without this the backend hits `arrowType!!` in
                // getJvmDescriptor and NPEs.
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
            // Body type is known but some params couldn't be inferred
            // (e.g., they only appear inside quote blocks or are purely symbolic).
            // Default unresolved params to Atom.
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
                        // A `!`-run sees only what has been imported into `&self` BEFORE it.
                        // Everything else — an ordinary function, hoisted and resolved at call
                        // time — keeps the unbounded view.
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
     * The source's `import!` directives keyed by the ordinal of the `!`-run that performs them.
     * `FunctionRewriter` has already split every top-level `!`-form into `__main_<k>` in source
     * order, so the ordinal IS the program order — no separate bookkeeping is needed. Each entry
     * is (target space, imported module); the target is `&self` as written, a named space, or —
     * for a directive spliced out of an imported module — that module's own name (see
     * `ImportResolutionPass.rebindSelf`).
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
     * of the imports performed STRICTLY BEFORE it. Transitive because an import copies the source
     * module's space as it stands, and a module has by then imported its own dependencies into
     * itself — f1's `g` lives in moduleC, which moduleA imports into itself at run 4, and moduleA
     * reaches `&self` at run 10, so `g` is resolvable from run 11 on and not at run 9. An import
     * into a NAMED space contributes nothing to `&self` unless that space is itself reachable.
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
        // If arrowType is still null after resolving, try to infer it.
        // This handles purely symbolic functions like (= (And T T) T)
        // where body type is known but no explicit type annotation exists.
        if (functionDefinition.arrowType == null && functionDefinition.name != FunctionRewriter.MAIN) {
            val bodyType = functionDefinition.body.type
                ?: inferBodyTypeFromMatch(functionDefinition.body)
                ?: inferBodyType(functionDefinition.body)
            if (bodyType != null) {
                functionDefinition.body.type = bodyType
                // Prefer a type inferred into the scope (e.g. `$m` pinned to Int by
                // an arithmetic operand or a comparison) over the head param
                // Variable's own type: the head's param instances are distinct
                // objects from the body occurrences and never receive the inferred
                // type directly, so reading `param.type` alone would freeze an
                // arithmetic-only parameter at Atom.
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
        // Atom and Any are the dynamic top: any value is assignable to them (the
        // call site boxes a primitive as needed). Without this, passing an Int to
        // an Atom-typed parameter — routine when a self-recursive callee's param
        // type is still the provisional Atom — is falsely reported as an
        // incompatibility instead of being boxed.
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
        // [executeSpecialHeads] additionally treats a Special-headed sub-form (arithmetic) as
        // executable, which is what turns c1's `(ln (+ 2 2))` into `(ln 4)`: unresolved, the `(+ 2 2)`
        // stays untyped and codegen quotes it as a thunk. OFF by default, because a Special-headed
        // form inside genuine data must stay inert — c3's `(stv (* 0.8 (s-tv (TV …))) …)` is a data
        // template whose `(* …)` is not reducible at that point, and executing it hands the
        // multiplication an unbound Variable.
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
                // If the expected type is Atom, this expression is data (a constructor),
                // not a function call — don't try to resolve its head symbol.
                // Exception: a Special head (flat-map?/map?/if/arithmetic/…) is always
                // an executable form, even in an argument position with expected type
                // Atom — route it through resolveExpression so it receives its resolved
                // symbol and SeqType. Without this, a nested (flat-map? …) passed as a
                // call argument (e.g. inside `(ift (flat-map? …) …)`) would be stamped
                // Atom and reach codegen unresolved.
                val head = atom.atoms.firstOrNull()
                if (suggestedType == GroundedType.ATOM && head !is Special &&
                    resolve((head as? Symbol)?.name ?: "") == null
                ) {
                    atom.type = GroundedType.ATOM
                    // Applicative order: a data constructor does not suppress reduction of
                    // its arguments. Descend through the (data) constructor and resolve any
                    // reducible call nested inside — e.g. `(Cons (Bind $x (ev $e $env)) …)`,
                    // so codegen evaluates `(ev …)` and stores its VALUE, not an inert thunk.
                    // Pure data (symbols, literals, unknown sub-constructors) is left inert.
                    // Scan ALL elements including the head: for a plain tuple whose head is
                    // itself a call — `((add-atom …) (remove-atom …))`, the argument of
                    // `hide`/`superpose` — element 0 is a value too and must be reduced.
                    // A Symbol constructor head (`Cons`) is a no-op in resolveNestedCallsInData
                    // (not an Expression), so genuine constructors are unaffected.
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
                    // Variable not in scope — could be a match-time pattern variable
                    // (e.g., nested destructuring in Match branches).
                    // Default to Atom type; only report error if type was explicitly expected.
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
                    // A lambda can legitimately have MORE parameters than its suggested arrow type
                    // declares: the branch lambdas of `letMatch` / `unifyMatch` take one argument
                    // per variable in the PATTERN, a count no system-function declaration can
                    // state. Those parameters carry bindings read out of a match, so `Atom` is
                    // their type. Indexing blindly threw ArrayIndexOutOfBounds and killed the
                    // whole compile (a 4-variable `unify` pattern is enough — the reference
                    // stdlib's `get-doc` uses one).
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
                    // If no suggested type, this is just a plain symbol constant (e.g., T, F)
                    // — not a function reference, so no error needed.
                    //
                    // A BUILTIN's name where a function is expected — `(apply not False)` — is the
                    // operator passed as a value: data here, applied through the variable-head
                    // dispatch that links grounded operators at run time.
                    if (suggestedType is ArrowType && isBuiltinName(atom.name)) {
                        atom.type = GroundedType.ATOM
                        return
                    }
                    if (suggestedType != null) {
                        messageCollector.add(CannotResolveSymbolMessage(atom.name, atom.position))
                    }
                    return
                }
                // Where no FUNCTION is expected — a data slot, a tuple, a rule's result, an untyped
                // parameter — the name is the symbol, as in the reference: `(justdata f 2)` is data
                // holding `f`, and `((notjustdata 42) 21)` applies the returned `f` through the
                // variable-head dispatch. Eta-expanded there, a `JettaLambda` object landed in an
                // `Atom[]` (ArrayStoreException) or printed as `(lol (JettaLambda$0@… 42))`.
                if (suggestedType !is ArrowType) {
                    atom.type = GroundedType.ATOM
                    return
                }
                // A function's NAME where a function is expected — passed to a higher-order
                // parameter declared as an arrow. It eta-expands into `(\ params (f params))` below.
                //
                // An incompatibility can only be reported when there is something to compare:
                // both a type expected here and a declared arrow type. Neither is guaranteed —
                // an argument slot typed `Atom`, or any value position with no expectation at
                // all, gives no suggested type, and an untyped callee has no arrow type — and
                // asserting them threw instead (the `!!`s this replaces).
                val declared = def.arrowType
                if (suggestedType != null && declared != null && suggestedType != declared) {
                    messageCollector.add(IncompatibleTypesMessage(suggestedType, declared, atom.position))
                    return
                }
                if (declared == null) {
                    // Nothing to build a typed reference from. The name stays a plain atom and
                    // the application it ends up in is reduced by runtime dispatch.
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
                // An ArrowType atom in a value position (not a type annotation) — e.g.
                // the literal `(-> Number Number Number)` on the RHS of `assertEqual`,
                // or the result of evaluating `(get-type +)`. It's inert data; the
                // resolver just stamps its type. Codegen turns it into a runtime atom.
                atom.type = atom.type ?: GroundedType.ATOM
            }

            is Special -> {
                // A bare Special in a VALUE position — an operator used as data, e.g. an
                // element of a data tuple like `(superpose (+ - *))` where `+`/`-`/`*` are
                // selected as symbols and later applied via variable-head dispatch
                // (`(ev (Bin $op …)) → ($op …)`). A Special can only reach resolveAtom as an
                // operand/element (an operator that HEADS an expression is handled by the
                // Expression case), so stamping it inert ATOM here is narrow: it rescues a
                // case that previously crashed and never touches operator-as-head reduction.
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
        rewriter.add { CanonicalFormRewriter(messageCollector, this) }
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
        // A grounded operator applied to the wrong number of operands is DATA, not a call — the
        // Special branches below each destructure a fixed shape and would otherwise throw. Same
        // policy as the arity guard on a user-defined function below: leave the form inert,
        // resolve what is inside it, and let the runtime reduce the completed application.
        if (expression.isMisappliedSpecial()) {
            expression.type = GroundedType.ATOM
            expression.arguments().forEach { resolveAtom(it, scope) }
            return
        }
        when (val atom = expression.atoms[0]) {
            is Symbol -> {
                val resolved = resolve(atom.name, expression.arguments().size)
                val expectedArity = resolved?.arrowType()?.let { it.types.size - 1 }
                // The guard used to require `definedFunctions[atom.name] != null`, i.e. it only
                // covered USER-defined callees. A system function has no entry there, so an
                // over-applied one walked straight into `arrowType.types[index]` below and threw
                // IndexOutOfBounds (hit while parsing the reference `stdlib.metta`). Arity is a
                // property of the resolved symbol, whoever owns it.
                if (resolved != null && expectedArity != null &&
                    expression.arguments().size != expectedArity
                ) {
                    // Arity mismatch on a user-defined function: an under-application
                    // like `(S Z)` for 3-ary S, or a partial like `(K $x)`. This is NOT
                    // a JVM-invokable call — it's an inert MeTTa expression (data). Leave
                    // `resolved` null so codegen emits a quoted expression; runtime
                    // dispatch (JettaCallSite) can still reduce it via a matching `(= …)`
                    // space rule. Without this guard, codegen would emit an INVOKESTATIC
                    // with the function's full arity and the verifier/frame computation
                    // fails on the argument-count mismatch.
                    expression.type = GroundedType.ATOM
                    expression.arguments().forEach { resolveAtom(it, scope) }
                } else if (resolved != null) {
                    val arrowType = resolved.arrowType()
                    expression.arguments().mapIndexed { index, arg ->
                        if (atom.name == SUPERPOSE && arg is Expression) {
                            // operator-as-data: `superpose` enumerates its argument tuple as
                            // DATA, so a Special/operator head inside it — `(superpose (+ - *))`
                            // — is NOT executed as arithmetic; the operators pass through as
                            // symbols to be applied later by variable-head dispatch
                            // (`(ev (Bin $op …)) → ($op …)`). This is keyed on the CALLEE
                            // (superpose), never on `suggestedType == ATOM`: an untyped
                            // function's ATOM-defaulted param still reduces its arguments as
                            // before. Genuine Symbol-headed nested calls inside the tuple are
                            // still reduced (applicative order) by resolveNestedCallsInData.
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
                    // A name that resolves but is NOT YET VISIBLE here (its module is imported
                    // into `&self` further down the file) must lose any stamp an earlier pass
                    // left on it. The first resolution rounds run while `__main` is still one
                    // monolithic run — there is no ordinal to gate on — so `(g 3)` gets a
                    // `.resolved` then; this pass runs after the split and must retract it, or
                    // codegen emits the static call anyway (f1 :56).
                    // The stale TYPE has to go with it: the earlier pass stamped the callee's
                    // return type (`Int` for `g`), and codegen would then emit an inert
                    // Expression while promising a primitive on the stack (VerifyError).
                    // Un-resolved application = data = ATOM.
                    if (isShadowedByVisibility(atom.name)) {
                        expression.resolved = null
                        expression.type = GroundedType.ATOM
                    }
                    // Always track as unresolved so subsequent passes can retry
                    unresolvedElements[expression.id] = AtomWithTypeInfo(expression, scope)
                    if (definedFunctions[atom.name] == null) {
                        // If the enclosing function has a Match body, unresolved symbols
                        // in expression-head position are data constructors (e.g., And, Pair)
                        // that should be quoted, not reported as errors.
                        // Also skip error if any param is typed Atom — the function accepts
                        // dynamic values so unresolved symbols are constructors.
                        if ((scope.functionDefinition is FunctionDefinition &&
                                    scope.functionDefinition.body is Match) ||
                            scope.functionDefinition.params.any { it.type == GroundedType.ATOM }
                        ) {
                            expression.type = GroundedType.ATOM
                            expression.arguments().forEach { resolveAtom(it, scope) }
                        } else {
                            // An unresolved head is DATA. The reference interpreter has no notion
                            // of an unresolved symbol at all — a head with no `=` rule leaves the
                            // application inert — so this is reported only where JeTTa cannot
                            // REPRESENT that: see [demandsGroundedResult].
                            if (demandsGroundedResult(scope)) {
                                messageCollector.add(CannotResolveSymbolMessage(atom.name, atom.position))
                            }
                            // Reported or not, treat the application as the inert data it is and
                            // resolve the reducible sub-calls in its ARGUMENTS: an unknown head does
                            // not suppress reduction of what it is applied to (c1 `(ln (+ 2 2))` →
                            // `(ln 4)`). Without this the arguments were left untyped, so codegen
                            // quoted `(+ 2 2)` as a thunk. Via [resolveNestedCallsInData], not a bare
                            // `resolveAtom`, so genuine data — in particular a bare function NAME in
                            // an argument slot — is left alone instead of being resolved as a
                            // function reference against a null suggested type.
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
                    // Either branch may still be untyped if it contains an unresolved
                    // grounded call (e.g. `(superpose ())` before that built-in is
                    // implemented). Fall back to ATOM rather than crashing.
                    val thenT = thenBranch.type ?: GroundedType.ATOM
                    val elseT = elseBranch.type ?: GroundedType.ATOM
                    // A homogenized multivalued `if` stays a List. CanonicalFormRewriter
                    // seq-wraps the scalar arm of an `if` whose other arm is a multivalued
                    // (List) call, so both arms are Lists (upholding "multivalued `-> T` is
                    // physically `List<T>`"). If either arm is a SeqType, the `if` is a
                    // SeqType — and BOTH arms must carry the SAME element type so the
                    // consuming map?/flat-map? lambda (typed to that element) can unbox
                    // uniformly. A seq-wrapped scalar arm's element type came from the scalar
                    // (typically Atom); re-pin that seq artifact to the more specific element
                    // type (a grounded value beats Atom) so emitSeq unwraps its Grounded
                    // instead of leaving a raw Atom (Grounded→Number CCE downstream).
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
                    // D2.4 (increment 1): `==`/`!=` are grounded `(-> $t $t Bool)` — both
                    // operands must share a type. A concrete numeric-vs-String mismatch is an
                    // eval-time type error (hyperon yields `(Error <expr> (BadArgType …))`).
                    // Stamp the node ATOM so codegen routes it onto the value path (emitting the
                    // `(Error …)` atom) instead of the Bool comparison path — where an integer
                    // opcode over a String operand would VerifyError. Genuine Bool comparisons
                    // and structural `==` over two references are left untouched.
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
                    // An operand that cannot be computed leaves the comparison without a Bool
                    // value, so the whole form stays inert data (c1 `(> 4 (+ ln 2))`). Unlike
                    // `==`/`!=`, order comparisons have no symbolic fallback to fall back to.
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
                    // A map? lambda whose body is a void/Unit call — e.g. mapping `println`
                    // over a multivalued bag, `(map? (\ _x (println _x)) (pick))` — must
                    // still return a reference for the `JettaFunction` SAM: emitCall
                    // leaves a null placeholder on the stack after a void call, and the
                    // lambda ARETURNs it. A Unit/primitive return type would emit a void
                    // return / IRETURN of that null → VerifyError. Retype the lambda's
                    // return (and the map?'s element) as ANY so codegen ARETURNs; the map?
                    // then yields a bag of Units (side effects already happened).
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
                    // flat-map? FLATTENS: its lambda returns a List<B> and the result is
                    // List<B>, not List<List<B>> (runtime `simpleFlatMap` splices each
                    // sub-list's elements into one flat list). So when the body is already a
                    // Seq, that IS the result type — wrapping it again over-nests the SeqType
                    // (`Atom**`/`Atom***` for chained flat-maps like `gen`), which drives
                    // codegen to build a `List[]` and then ArrayStore a bare element into it.
                    // A non-Seq body (defensive / degenerate) still gets one Seq layer.
                    expression.type =
                        if (bodyType is SeqType) bodyType else SeqType(bodyType, lambda.body.position)
                    expression.resolved = flatMapSymbol
                }

                Predefined.QUOTE -> {
                    // A quoted form is inert data. Stamp it Atom: callers that pass a
                    // (quote …) as an argument with expected type Atom relied on the
                    // resolveAtom data-shortcut for this type; now that Special heads are
                    // routed here, set it explicitly.
                    expression.type = GroundedType.ATOM
                }

                Predefined.ANNOTATION,
                Predefined.PATTERN,
                Predefined.TYPE,
                Predefined.ARROW -> {
                    // Specials used as data heads (curried `(= ((K $x) $y) …)`,
                    // meta-rule `(= (= $x $x) T)`, tuple type tag `(: (A B) …)`,
                    // doc/annotation `(@ doc-string …)`, or a type form sitting in
                    // a value position). The rewriter-fallback (21bbee2) routes
                    // them to the space as facts; here in resolve they're inert
                    // data — type ATOM, recurse to resolve sub-atoms.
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
                // Inline lambda application `((\ ($x …) body) arg …)` — the shape
                // `let` desugars into. Resolve the argument(s) first so their types
                // are known, propagate them onto the bound parameters, then resolve
                // the lambda body (so grounded calls such as superpose/collapse inside
                // it are resolved, not left inert). The application's type is the
                // body's resolved type — which may be multivalued (Atom*) when the
                // body is e.g. `(superpose …)`.
                val args = expression.arguments()
                args.forEach { resolveAtom(it, scope) }
                if (atom.params.size == args.size) {
                    val paramTypes = atom.params.mapIndexed { index, param ->
                        param.type ?: args[index].type?.let { argType ->
                            // A multivalued argument (SeqType) is ITERATED: the map?/flat-map?
                            // lift feeds the lambda one element at a time, so the param is
                            // element-typed — e.g. `(let $e (gen $d) …)` binds $e to each of
                            // gen's results, not to the whole bag. Typing it as the SeqType
                            // makes the body treat the element as a List (Symbol→List CCE).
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
                // Expression with a non-functional head — a literal `(2 7)` tuple,
                // a `((-> A B) ...)` type form used as data, etc. The whole
                // expression is inert data; recurse to resolve sub-atoms.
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
            // An element may be an untyped constructor symbol (e.g. a seq-wrapped `nil`
            // arm of a multivalued `if`) whose type resolveAtom leaves null; treat it as
            // the generic ATOM element rather than crashing.
            elementType = unifyType(elementType, it.type ?: GroundedType.ATOM)
        }
        return SeqType(elementType ?: GroundedType.ATOM, expression.position)
    }

    private fun unifyType(lhsType: Atom?, rhsType: Atom): Atom {
        if (lhsType == null || lhsType == rhsType) return rhsType
        return GroundedType.ANY // FIXME: too narrow, please introduce NUMBER
    }

    // Pick the more specific of two element types when homogenizing the arms of a
    // multivalued `if`. Atom / ANY are the dynamic "top" — a concrete grounded value
    // (Int, Double, …) on the other side wins, so a seq-wrapped scalar arm inherits the
    // real element type of the other (List) arm. Genuinely conflicting concrete types
    // fall back to unifyType (ANY).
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
     * Resolve a call head knowing how many arguments the CALL SITE passes. A builtin still wins
     * a tie, but it no longer wins when it could not serve the call at all: hyperon's
     * `he_minimalmetta.metta` defines `(= (div $x $y $accum) …)` on top of the grounded `div/2`
     * and calls the three-argument one, and resolving by name alone handed that call the
     * builtin, whose arity does not match — so the caller marked the application inert and
     * `(div 350000 5 0)` never reduced, with no method emitted and no diagnostic.
     *
     * Falls back to the by-name answer when neither candidate matches, leaving the existing
     * arity-mismatch handling (inert application + runtime dispatch) exactly as it was.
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
        // More than one visible module defines this name: the call answers with the union of
        // their results, so its type gains a bag and it counts as multivalued from here on
        // (`MarkMultivaluedFunctionsRewriter` reads `isMultiValued` off the resolved symbol, and
        // `Expression.type` is stamped from this arrow type).
        val arrowType = primary.arrowType?.let {
            ArrowType(it.types.dropLast(1) + SeqType(it.types.last()))
        }
        return ResolvedSymbol(primary.toJvm(), arrowType, true, alternatives.map { it.toJvm() })
    }

    /**
     * The owner a call to [name] links against: the single-owner entry when it is visible here,
     * otherwise ANY visible owner of that name.
     *
     * The fallback matters because `resolvedFunctions` keeps only the LAST module compiled, which
     * need not be the one in scope: with two modules defining `h`, importing only the other one
     * left the call inert, since the sole candidate the table offered was invisible. Reached only
     * under ordered visibility (inside a `!`-run) and only when a second owner exists, so the
     * one-name-one-method case is untouched.
     */
    private fun primaryOwner(name: String): SymbolDef? {
        val recorded = resolvedFunctions[name] ?: return null
        if (isOwnerVisible(recorded.owner)) return recorded
        return functionOwners[name].orEmpty().firstOrNull { isOwnerVisible(it.owner) }
    }

    /**
     * The OTHER visible modules that define [name] — empty in the ordinary one-name-one-method
     * case. `import!` copies each module's `(= …)` rules into `&self`, so when two imported
     * modules both define `dup` the reference interpreter keeps both rules and unions their
     * answers (f1_imports :114). JeTTa compiles each module separately, so the union has to be
     * built at the call site out of the several compiled methods.
     *
     * Deliberately narrow — every condition here is load-bearing:
     *  - only inside a `!`-run ([visibleOwners] non-null), and only over owners in that run's
     *    visible set. [isOwnerVisible] is permissive for an owner no `import!` names (the REPL
     *    compiles every input as its own class, `compileMultipleSources` may be handed unrelated
     *    files); unioning across those would turn a plain redefinition into non-determinism.
     *  - the primary owner must be in that set too, for the same reason.
     *  - identical JVM descriptor, because the union evaluates the arguments ONCE and feeds the
     *    same values to every owner.
     *  - scalar owners only: each call contributes one element to the bag. A multivalued owner
     *    would return a bag of its own, which is a concatenation, not an element.
     *  - a value to contribute at all, so nothing that returns `void`.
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
     * A cross-module symbol means nothing until its module has been imported into `&self`, and
     * `import!` is order-sensitive, so a name that resolves inside one `!`-run need not resolve
     * inside an earlier one. [visibleOwners] is the set in effect for the definition being
     * resolved right now; `null` means "unbounded" — every non-run context (an ordinary function,
     * which is hoisted and resolved at call time, and every caller outside [resolveSource]).
     */
    private var visibleOwners: Set<String>? = null

    /**
     * The modules this source actually names in an `import!`. ONLY these are gated: an owner the
     * file never imports keeps the permissive pre-existing behaviour, which several other callers
     * depend on — the REPL compiles each input as its own class, so a function from an earlier
     * line has a different owner and no import schedule mentions it, and `compileMultipleSources`
     * may be handed unrelated files that have always seen each other.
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
     * Does the result of the enclosing scope have to be a CONCRETE JVM value, one that an
     * inert Expression cannot stand in for?
     *
     * This gates the "can not resolve symbol" diagnostic on an unresolved application head.
     * A head with no definition is data in MeTTa — nothing to report — but a declared `Int`
     * return is an `ireturn`, and handing it a quoted Expression means a VerifyError at load
     * time instead of a wrong answer. So the message survives exactly where the program is
     * unrepresentable rather than merely symbolic: `(: bar (-> Int)) (= (bar) (foo 1 2))`
     * keeps it, while `(: undefined-doc-function-type (-> Expression Type))` returning the
     * data tuple `(%Undefined%)` (reference `stdlib.metta`) does not.
     *
     * The condition this replaces keyed on the enclosing function's PARAMS — some param typed
     * `Atom`, or a `Match` body. That rested on type erasure rather than on meaning: `Number`,
     * `Type` and user types are absent from [GroundedType] and erase to `ATOM`, so they were
     * silently accepted, while `Expression`, `Bool` and `String` — no less data-carrying —
     * were not. An untyped or `Atom`/`Any`/`Expression`-returning scope is unaffected either
     * way; it is representable, so it stays silent.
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