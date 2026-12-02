package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.runtime.functions.JettaLinkRegistry
import net.singularity.jetta.runtime.functions.JitEnvRegistry
import net.singularity.jetta.runtime.space.ManifestExtension
import net.singularity.jetta.runtime.space.ManifestV2
import net.singularity.jetta.runtime.space.Space
import net.singularity.jetta.runtime.space.ArtifactSource
import net.singularity.jetta.runtime.space.SpaceDirectorySerializer
import net.singularity.jetta.runtime.space.SpaceId
import net.singularity.jetta.runtime.space.SpaceImpl
import net.singularity.jetta.runtime.space.SpaceRegistry
import java.nio.file.Path
import kotlin.io.path.exists

/**
 * The running program: [init] loads its spaces, and the run watermark decides which of its facts
 * and rules the current `!`-form sees. Also the few helpers codegen calls directly.
 *
 * The builtins live by topic: [Spaces], [States], [AtomOps], [Docs], [TypeChecks], [Evaluation].
 */
object JettaProgram {
    private var dataDir: Path = Path.of(".")

    /**
     * The space name of the program currently running (the last [init]) — the runtime
     * `&self`. JIT-eval bakes it into eval'd code. One running program per JVM;
     * `@Volatile` is visibility only.
     */
    @Volatile
    internal var currentSpaceName: String? = null
        private set

    @JvmStatic
    fun currentSpaceName(): String? = currentSpaceName

    /** The registry name of `&self`; empty before the first [init]. */
    internal val selfSpaceName: String get() = currentSpaceName ?: ""

    /** The running program's own space. */
    internal fun selfSpace(): Space = SpaceRegistry.getOrCreate(SpaceId.FromModule(selfSpaceName))

    /**
     * Ordered-top-level-semantics watermark: the number of `&self` facts declared above the
     * running top-level `!`-run in source order; `< 0` means no filtering. Set by the
     * `set-watermark!` step `FunctionRewriter.mkMain` emits before each run, reset in [init].
     * Space queries, `get-type`, `get-doc` and type checks see only the atoms visible at the
     * run's position — hyperon's interleaved model. `@Volatile` is visibility only.
     */
    @Volatile
    internal var currentWatermark: Int = -1
        private set

    /** The current ordered-top-level visibility cutoff; `< 0` = no filtering. Read by
     *  [net.singularity.jetta.runtime.space.SpaceImpl.match] to hide facts declared below the
     *  running `!`-form. */
    @JvmStatic
    fun currentWatermark(): Int = currentWatermark

    /**
     * The `set-watermark!` builtin — the generated per-run prologue for ordered top-level
     * semantics. [w] is a `Grounded<Int>` fact count, stored as the visibility cutoff.
     * Compiler-internal (emitted by `FunctionRewriter`); impure, so excluded from memoization
     * (see `Externals`).
     */
    @JvmStatic
    fun `set-watermark!`(w: Atom): Atom {
        currentWatermark = ((w as? Grounded<*>)?.value as? Number)?.toInt() ?: -1
        // The first watermark is set before the first run it guards, so the store holds
        // exactly the static facts here — see SpaceImpl.sealStaticPrefix.
        (selfSpace() as? SpaceImpl)?.sealStaticPrefix()
        return UNIT_ATOM
    }

    /**
     * Is the `=` rule at source ordinal [ordinal] visible to the current run? A compiled Match
     * branch consults this, so a rule declared below the running `!`-form is skipped. Only
     * rules preceded by a run emit the call; a watermark `< 0` makes every rule visible.
     */
    @JvmStatic
    fun isRuleVisible(ordinal: Int): Boolean {
        val wm = currentWatermark
        return wm < 0 || ordinal < wm
    }

    @JvmStatic
    fun setDataDir(path: Path) {
        dataDir = path
    }

    /**
     * Reset registry, clear binding stack, then load this program's storage
     * artefacts into the registry.
     *
     * Strategy dispatch happens via the manifest extension:
     *  - **deep-copy** — load `<programName>.jtsf` plus every `loadModules` entry, each
     *    registered under `SpaceId.FromModule(name)` as an independent [SpaceImpl], so
     *    mutations stay scoped to one module.
     *  - **alias** — not implemented.
     *
     * Without a manifest an empty space is registered under [programName].
     */
    @JvmStatic
    fun init(programName: String) = initInternal(programName, null, null)

    /**
     * Init with a space fingerprint baked into the compiled program (see `SpaceDigest`).
     * Emitted by the AOT `__main`. When artifacts are present, they must carry the
     * fingerprint the program was compiled against; a mismatch throws rather than running
     * against stale artifacts. Missing artifacts are tolerated (empty space): a program's
     * `=` rules are compiled to functions, so most never touch the space.
     */
    @JvmStatic
    fun init(programName: String, expectedAtomCount: Int, expectedContentHash: String) =
        initInternal(programName, expectedAtomCount, expectedContentHash)

    private fun initInternal(programName: String, expectedAtomCount: Int?, expectedContentHash: String?) {
        SpaceRegistry.reset()
        Matcher.clearTop()
        States.reset()
        Spaces.reset()
        currentSpaceName = programName
        currentWatermark = -1
        Pragmas.reset()

        // `-Djetta.dataDir=<dir>` points the loader at the artifacts directory regardless
        // of cwd.
        System.getProperty("jetta.dataDir")?.let { dataDir = Path.of(it) }

        // Same-JVM execution (REPL): no `.jtsf` round-trip, so register the live
        // compile-time space under the running name. It is authoritative, so the
        // fingerprint check does not apply.
        JitEnvRegistry.current()?.let { env ->
            SpaceRegistry.register(SpaceId.FromModule(programName), env.space)
            return
        }

        // Load the linker table for variable-head dispatch (`($f x)` with `$f` naming a user
        // function). Not gated on the manifest: compiled functions exist whether or not the
        // program has space facts. A missing `.jctx` is a no-op.
        JettaLinkRegistry.load(
            dataDir,
            programName,
            Thread.currentThread().contextClassLoader ?: JettaProgram::class.java.classLoader,
        )

        val manifestFile = dataDir.resolve("$programName.manifest.json")
        if (!manifestFile.exists()) {
            // No artifacts: run against an empty space. Not an error — most programs never
            // query the space. The fingerprint check below fires only for artifacts from a
            // different build.
            SpaceRegistry.register(SpaceId.FromModule(programName), SpaceImpl())
            return
        }

        val (entrySpace, manifest) = SpaceDirectorySerializer.loadWithManifest(dataDir, programName)

        // Artifacts found — verify they belong to this compiled program.
        if (expectedAtomCount != null && expectedContentHash != null &&
            (manifest.atomCount != expectedAtomCount || manifest.contentHash != expectedContentHash)
        ) {
            throw spaceMismatch(programName, expectedAtomCount, expectedContentHash, manifest)
        }

        SpaceRegistry.register(SpaceId.FromModule(programName), entrySpace)

        when (val ext = manifest.extension) {
            is ManifestExtension.DeepCopy -> {
                ext.loadModules.forEach { mod ->
                    val moduleSpace = loadModuleSpace(mod.spaceId)
                        ?: throw IllegalStateException(
                            "module '${mod.spaceId}' is listed in $programName.manifest.json but its space " +
                                "was found neither under '${dataDir.toAbsolutePath()}' nor among the modules " +
                                "shipped with the compiler"
                        )
                    SpaceRegistry.register(SpaceId.FromModule(mod.spaceId), moduleSpace)
                }
            }
            is ManifestExtension.Alias ->
                TODO("Track 2F — alias-strategy runtime loading not yet implemented")
        }
    }

    /**
     * A module's space, from the program's artifact directory or else from the modules
     * shipped inside the compiler's jar (the standard library). Null when neither has it.
     * A module built alongside the program wins over a shipped one of the same name, as in
     * the compiler's interface resolution.
     */
    internal fun loadModuleSpace(moduleName: String): SpaceImpl? =
        runCatching {
            SpaceDirectorySerializer.loadOrNull(ArtifactSource.Directory(dataDir), moduleName)
        }.getOrNull()
            ?: runCatching {
                SpaceDirectorySerializer.loadOrNull(ArtifactSource.shipped(), moduleName)
            }.getOrNull()

    private fun spaceMismatch(
        programName: String,
        expectedCount: Int,
        expectedHash: String?,
        loaded: ManifestV2?,
    ): IllegalStateException {
        val found = if (loaded == null) {
            "no space artifacts were found under '${dataDir.toAbsolutePath()}'"
        } else {
            "the artifacts there hold ${loaded.atomCount} atoms (fingerprint ${loaded.contentHash})"
        }
        return IllegalStateException(
            "JeTTa space artifact mismatch for program '$programName': it was compiled " +
                "expecting $expectedCount atoms (fingerprint ${expectedHash ?: "?"}), but $found. " +
                "The .jtsf/.manifest.json are stale, from a different build, or absent — " +
                "recompile with bin/jettac, or run from the -d output directory (or set -Djetta.dataDir)."
        )
    }

    /** The unit atom `()` — hyperon's return value for the side-effecting space ops. */
    internal val UNIT_ATOM: Atom = Expression(emptyList())

    /**
     * The atoms of the running program's space (`&self`), clipped to [currentWatermark]: a run
     * sees only the facts declared above it in source order. A negative watermark means see
     * everything.
     */
    internal fun selfAtoms(): List<Atom> {
        val space = selfSpace()
        val all = space.getAtoms()
        val wm = currentWatermark
        if (wm < 0) return all
        // Own atoms come first in `getAtoms()`; only they are ordered by the watermark, and a
        // run-time `add-atom` stays visible (SpaceImpl.isVisible). What is read through an
        // import follows them, visible as the import made it.
        if (space !is SpaceImpl) return if (wm >= all.size) all else all.subList(0, wm)
        val own = space.getOwnAtoms().size
        return all.filterIndexed { i, _ -> i >= own || space.isVisible(i, wm) }
    }

    /**
     * Coerce a value being materialised INTO quoted data to an [Atom]. Called from
     * `emitQuote`'s variable arm for a slot whose static type is `Any`, i.e. whose JVM
     * type is `Object` and whose contents the compiler cannot narrow.
     *
     * A `String` here is codegen's space/token convention: a `&`-name in a value position is
     * lowered to its bare String, while in quoted data it is a `Symbol` (see [deref]). So it
     * becomes a `Symbol`, the form every space-taking builtin accepts. A genuine MeTTa string
     * never reaches this arm: it is already boxed as `Grounded` or an Atom.
     */
    @JvmStatic
    fun asQuotedAtom(value: Any?): Atom = when (value) {
        is BoundAtom -> asQuotedAtom(value.atom)
        is Atom -> value
        is String -> Symbol(value)
        null -> UNIT_ATOM
        else -> Grounded(value)
    }

    /**
     * Truthiness of a reduced condition value used where a boolean is required — a
     * predicate call or nested `if` in a condition position (`(if (is-var $x) …)`).
     * hyperon's booleans are the symbols `True`/`False`; a grounded `Boolean` is also
     * accepted. Anything else is false (so a non-matching / empty condition is falsey).
     */
    @JvmStatic
    fun isTruthy(value: Any?): Boolean {
        val v = value.bare()
        return when (v) {
            is Boolean -> v
            is Symbol -> v.name == "True"
            is Grounded<*> -> v.value == true
            // A multivalued call in a boolean slot yields a bag. A one-element bag is that
            // element; an empty bag is false, and so is a branching one, since a compiled
            // boolean condition cannot fork the `if`.
            is List<*> -> v.size == 1 && isTruthy(v[0])
            else -> false
        }
    }

    /**
     * A number handed to a primitive slot. A bag's elements arrive raw (`(seq $acc)` boxes an
     * `Integer`) or as atoms (`superpose` answers `Grounded`), so both are accepted.
     */
    @JvmStatic
    fun asNumber(value: Any?): Number = when (val v = value.bare()) {
        is Grounded<*> -> v.value as Number
        else -> v as Number
    }
}
