package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * A function a [Context] can resolve a call to: either compiled here ([func] is its definition)
 * or linked from a compiled module's `.jctx` interface ([linked] is that entry and [func] is null —
 * there is no body to analyse).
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

    /** The method a call links against, with which of its parameters arrive unreduced. */
    fun jvmMethod(): JvmMethod {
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
 * The names a [Context] resolves calls against: the registered builtins, every function compiled
 * or linked so far together with all the modules that define it, and the ordered module
 * visibility in effect for the definition being resolved.
 */
internal class SymbolTable private constructor(
    /** Every function defined in a resolved source or linked module, typed or not. */
    val definedFunctions: MutableMap<String, SymbolDef>,
    /** The functions a call can link to; for a name several modules define, the last registered. */
    private val resolvedFunctions: MutableMap<String, SymbolDef>,
    private val systemFunctions: MutableMap<String, ResolvedSymbol>,
    /** Every module that defines a name, beside [resolvedFunctions]' single owner. */
    private val functionOwners: MutableMap<String, List<SymbolDef>>,
) {
    constructor() : this(mutableMapOf(), mutableMapOf(), mutableMapOf(), mutableMapOf())

    /** A copy-on-write view of these tables: what the fork registers never reaches this one. */
    fun fork(): SymbolTable = SymbolTable(
        OverlayMap(definedFunctions),
        OverlayMap(resolvedFunctions),
        OverlayMap(systemFunctions),
        OverlayMap(functionOwners),
    )

    /**
     * Ordered module visibility — the compile-time twin of the runtime watermark.
     *
     * A cross-module name resolves only in `!`-runs after its module's `import!`. This is the set
     * in effect for the definition being resolved; `null` means unbounded (ordinary functions,
     * and every caller outside `Context.resolveSource`).
     */
    var visibleOwners: Set<String>? = null

    /**
     * The modules the source names in an `import!`; only these are gated. Other owners stay
     * visible: the REPL compiles each input as its own class, and `compileMultipleSources` may
     * be handed unrelated files that see each other.
     */
    var gatedModules: Set<String> = emptySet()

    /** Make [def] the function a call to its name links to. */
    fun register(def: SymbolDef) {
        resolvedFunctions[def.name] = def
        recordFunctionOwner(def)
    }

    /**
     * Record [def]'s owner among ALL the modules that define its name, beside the single-owner
     * [resolvedFunctions] (whose last writer wins). Keyed by owner, so the repeated resolution
     * rounds over one source refresh that module's entry instead of appending to it.
     */
    private fun recordFunctionOwner(def: SymbolDef) {
        val current = functionOwners[def.name].orEmpty()
        functionOwners[def.name] = current.filterNot { it.owner == def.owner } + def
    }

    /** A snapshot of the functions a call can link to, one per name. */
    fun resolvedFunctions(): List<SymbolDef> = resolvedFunctions.values.toList()

    fun addSystemFunction(resolvedSymbol: ResolvedSymbol) {
        systemFunctions[resolvedSymbol.jvmMethod.name] = resolvedSymbol
    }

    /** The builtin registered under [name], if any. */
    fun systemFunction(name: String): ResolvedSymbol? = systemFunctions[name]

    /** A name the runtime serves: a registered builtin, or a grounded operator spelled as a Special. */
    fun isBuiltinName(name: String): Boolean =
        systemFunctions.containsKey(name) || name in BUILTIN_OPERATOR_NAMES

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
            return ResolvedSymbol(primary.jvmMethod(), primary.arrowType, primary.multivalued)
        }
        // Several visible modules define this name: the call answers the union of their results,
        // so it is multivalued and its result type is a bag.
        val arrowType = primary.arrowType?.let {
            ArrowType(it.types.dropLast(1) + SeqType(it.types.last()))
        }
        return ResolvedSymbol(primary.jvmMethod(), arrowType, true, alternatives.map { it.jvmMethod() })
    }

    /**
     * The owner a call to [name] links against: the single-owner entry when it is visible here,
     * otherwise any visible owner of that name — [resolvedFunctions] keeps only the last module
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

    private fun isOwnerVisible(owner: String): Boolean {
        val visible = visibleOwners ?: return true
        return owner in visible || owner !in gatedModules
    }

    /** True when [name] is defined but NO module defining it is visible at this point. */
    fun isShadowedByVisibility(name: String): Boolean =
        systemFunctions[name] == null &&
            resolvedFunctions[name] != null &&
            primaryOwner(name) == null

    /**
     * The module interface for everything resolved here, serialized to `<program>.jctx`.
     * Two readers: the runtime (`JettaLinkRegistry`) reads the first four columns to link
     * `($f x)` to a compiled method, and the compiler reads whole entries when it imports an
     * already-compiled module — see [ModuleInterfaceEntry].
     *
     * Global across modules (the owner disambiguates). Skips synthetic entries (`__eval*`,
     * `__main*`), `main`, functions without an arrow type, and definitions shadowed by a builtin
     * (codegen emits no method for them).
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
                val jvm = def.jvmMethod()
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

    private companion object {
        /** Grounded operators the runtime links by symbol — `GroundedOps.OPS` / `UNARY_OPS`. */
        val BUILTIN_OPERATOR_NAMES = setOf(
            "+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "and", "or", "not",
        )
    }
}

/** A builtin's type, or the one its JVM descriptor implies when none is registered. */
internal fun ResolvedSymbol.arrowType(): ArrowType = arrowType ?: jvmMethod.arrowType()
