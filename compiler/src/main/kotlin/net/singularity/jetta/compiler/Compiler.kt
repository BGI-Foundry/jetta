package net.singularity.jetta.compiler

import net.singularity.jetta.compiler.backend.CompilationResult
import net.singularity.jetta.compiler.backend.DefaultRuntime
import net.singularity.jetta.compiler.backend.Emitter
import net.singularity.jetta.compiler.backend.JettaRuntime
import net.singularity.jetta.compiler.frontend.DefaultMessageRenderer
import net.singularity.jetta.compiler.frontend.Message
import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.MessageLevel
import net.singularity.jetta.compiler.frontend.ParserFacade
import net.singularity.jetta.compiler.frontend.Source
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.modules.ShippedModuleResolver
import net.singularity.jetta.compiler.modules.CompositeModuleResolver
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Run
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.getJvmClassName
import net.singularity.jetta.compiler.frontend.resolve.ModuleInterface
import net.singularity.jetta.compiler.frontend.rewrite.CompositeRewriter
import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter
import net.singularity.jetta.compiler.frontend.rewrite.ImportResolutionPass
import net.singularity.jetta.compiler.frontend.rewrite.LambdaRewriter
import net.singularity.jetta.compiler.frontend.rewrite.LetRewriter
import net.singularity.jetta.compiler.frontend.rewrite.ModuleCompilationCache
import net.singularity.jetta.compiler.frontend.rewrite.PrecompiledModuleResolver
import net.singularity.jetta.compiler.logger.LogLevel
import net.singularity.jetta.compiler.parser.antlr.AntlrParserFacadeImpl
import net.singularity.jetta.compiler.backend.registerExternals
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.formatter.TextIrFormatter
import net.singularity.jetta.compiler.frontend.resolve.getJvmClassName
import net.singularity.jetta.compiler.logger.LogConfig
import net.singularity.jetta.compiler.storage.DeepCopyStrategy
import net.singularity.jetta.compiler.storage.SpaceDigest
import net.singularity.jetta.compiler.storage.StorageStrategy
import net.singularity.jetta.runtime.space.ManifestExtension
import net.singularity.jetta.runtime.space.ModuleLoad
import net.singularity.jetta.runtime.space.SpaceDirectorySerializer
import net.singularity.jetta.runtime.space.SpaceImpl
import java.io.File
import java.nio.file.Path
import java.nio.file.Paths
import kotlin.io.path.Path

class Compiler(
    val files: List<String>,
    val outputDir: String,
    val runtime: JettaRuntime = DefaultRuntime(),
    val logLevel: LogLevel = LogLevel.DEBUG,
    val dumpIr: Boolean = false,
    val storageStrategy: StorageStrategy = DeepCopyStrategy,
    /** Where an `import!` looks for an already-compiled module before reading its source. */
    val precompiledModules: PrecompiledModuleResolver = PrecompiledModuleResolver.NONE,
    /**
     * Whether every program gets `(import! &self stdlib)` prepended, as the reference interpreter
     * loads its standard library for every program it runs. `--no-stdlib` opts out.
     */
    val autoImportStdlib: Boolean = true,
) {
    /**
     * The resolver an import actually consults: the caller's, with the modules shipped in the
     * compiler's jar always behind it, so the automatic stdlib import finds the library whatever
     * resolver is configured.
     */
    private val moduleResolver: PrecompiledModuleResolver =
        CompositeModuleResolver(listOf(precompiledModules, ShippedModuleResolver()))

    init {
        LogConfig.level = logLevel
    }

    fun compile(): Int {
        val sources = files.map {
            Source(it, File(it).readText())
        }
        val (success, messages) = compileMultipleSources(sources)
        val renderer = DefaultMessageRenderer()
        messages.forEach {
            println(renderer.render(it))
        }
        return if (success) 0 else 1
    }

    private fun MessageCollector.containsErrors(): Boolean =
        list().find { it.level == MessageLevel.ERROR } != null

    private fun addSystemFunctions(context: Context) {
        registerExternals(context)
    }

    fun compileMultipleSources(sources: List<Source>): Pair<Boolean, List<Message>> {
        val messageCollector = MessageCollector()
        val context = Context(messageCollector, runtime.mapImpl, runtime.flatMapImpl, SpaceImpl())
        addSystemFunctions(context)
        val parser = createParserFacade()
        val cache = ModuleCompilationCache()
        val importPass = ImportResolutionPass(parser, cache, messageCollector, moduleResolver)

        // Phase 1: parse user sources and resolve their imports, filling the cache with every
        // transitively-imported module.
        val userParsed = sources.map { source ->
            println("Compiling ${source.filename}")
            val raw = parser.parse(source, messageCollector)
            importPass.resolve(withAutomaticStdlibImport(raw), Paths.get(source.filename))
        }

        // A module imported as artifacts contributes only its interface and its atoms — no
        // rewriting or codegen. Both must be in place before the rewriter chain, which already
        // asks the context whether a head resolves.
        cache.precompiled.values.forEach { module ->
            context.addLinkedModule(module.entries)
            module.atoms.forEach(context.getSpace()::add)
        }

        // Phase 2: a deterministic compilation queue. Every module comes after the modules it
        // imports, and user sources come last, so a function is registered with the Context
        // before any caller is resolved (an unresolved call is emitted as inert data).
        val allSources: List<ParsedSource> = dependencyOrder(cache) + userParsed

        // Rewrite per source, collecting each module's own atoms for its `.jtsf`. The shared
        // `context.getSpace()` still receives every atom: the resolver and indexer need the merged view.
        val atomsBySource = mutableMapOf<ParsedSource, MutableList<Expression>>()
        val parsed = allSources.map { source ->
            val collector = mutableListOf<Expression>()
            atomsBySource[source] = collector
            val rewriter = CompositeRewriter()
            rewriter.add {
                FunctionRewriter(
                    messageCollector, context.getSpace(), collector,
                    isReducibleName = { context.resolve(it) != null },
                    inertParamsOf = { context.resolve(it)?.jvmMethod?.inertAtomParams.orEmpty() },
                )
            }
            rewriter.add { LetRewriter() }
            rewriter.add { LambdaRewriter(messageCollector) }
            val result = rewriter.rewrite(source)
            context.addExternalFunctions(result)
            result
        }

        if (messageCollector.containsErrors()) {
            return false to messageCollector.list()
        }
        val resolved = parsed.map { context.resolve(it) }

        if (dumpIr) {
            dumpIrFiles(resolved)
        }

        // Phase 3: per-module storage. Every compiled source, user entry or imported module,
        // gets its own `.jtsf` holding the space the strategy computes for it (DeepCopy: its own
        // atoms; `import!` copies at run time). The strategy is keyed by pre-rewrite ParsedSource.
        val importsBySource: Map<ParsedSource, Set<Path>> = run {
            val byCanonical: Map<Path, ParsedSource> = buildMap {
                putAll(cache.resolved)
                userParsed.forEach { put(canonicalPath(it), it) }
            }
            cache.imports.entries.mapNotNull { (importerPath, targets) ->
                val importer = byCanonical[importerPath] ?: return@mapNotNull null
                importer to targets.toSet()
            }.toMap()
        }
        val spaces = storageStrategy.computeSpaces(
            userSources = userParsed,
            cache = cache,
            atomsBySource = atomsBySource,
            importsBySource = importsBySource,
        )

        // resolved[i] corresponds to allSources[i]; spaces are saved under the resolved source's
        // class name, which the bytecode looks up at runtime. The fingerprint goes into both the
        // manifest and the class, so JettaProgram.init can verify the artifacts match.
        val fingerprints = mutableMapOf<String, SpaceDigest.Fingerprint>()
        // Per program, the names with a `(: f …)` declaration: only those get the eval-time
        // type-check prologue, so untyped code stays uninstrumented.
        val declaredTypeNamesByProgram = mutableMapOf<String, Set<String>>()
        val declaredArrowNamesByProgram = mutableMapOf<String, Set<String>>()
        allSources.forEachIndexed { i, preRewriteSource ->
            val resolvedSource = resolved[i]
            val programName = resolvedSource.getJvmClassName().substringAfterLast('/')
            val space = (spaces[preRewriteSource] as? SpaceImpl) ?: SpaceImpl()
            val fingerprint = SpaceDigest.of(space.getAtoms())
            fingerprints[programName] = fingerprint
            declaredTypeNamesByProgram[programName] = Emitter.declaredTypeNamesOf(space.getAtoms())
            declaredArrowNamesByProgram[programName] = Emitter.declaredArrowNamesOf(space.getAtoms())
            val ext = withPrecompiledModules(
                storageStrategy.manifestExtensionFor(preRewriteSource, cache, importsBySource),
                preRewriteSource,
                cache,
            )
            SpaceDirectorySerializer.save(
                space = space,
                directory = Path(outputDir),
                programName = programName,
                manifestExtension = ext,
                strategyKind = storageStrategy.kind,
                atomCount = fingerprint.atomCount,
                contentHash = fingerprint.contentHash,
            )
        }

        // The module interface, written as `<program>.jctx` beside each `.class`. JettaProgram.init
        // loads it so JettaCallSite can link `($f x)` to a compiled method, and the compiler reads
        // it to call into an already-compiled module. Context-global, so every `.jctx` carries
        // every resolved function.
        val linkerTableText = ModuleInterface.renderAll(context.linkerTable())

        resolved.forEach {
            // autoTable = true: AOT is a closed world (rules fixed at compile), so memoizing
            // pure/deterministic recursive functions is sound without cache invalidation.
            val programName = it.getJvmClassName().substringAfterLast('/')
            val fingerprint = fingerprints[programName]
            val emitter = Emitter(
                emitMain = true,
                autoTable = true,
                spaceAtomCount = fingerprint?.atomCount,
                spaceContentHash = fingerprint?.contentHash,
                declaredTypeNames = declaredTypeNamesByProgram[programName] ?: emptySet(),
                declaredArrowNames = declaredArrowNamesByProgram[programName] ?: emptySet(),
            )
            val compiled = emitter.emit(it)
            compiled.forEach(::writeResult)
            writeLinkerTable(programName, linkerTableText)
        }
        return true to messageCollector.list()
    }

    /**
     * Append the linked modules [source] imports to its manifest extension.
     *
     * The strategy walks only parsed sources, so it misses precompiled modules; `init` still
     * needs them listed to register their spaces for the runtime `(import! …)` to copy from.
     */
    private fun withPrecompiledModules(
        extension: ManifestExtension,
        source: ParsedSource,
        cache: ModuleCompilationCache,
    ): ManifestExtension {
        val names = cache.precompiledImports[canonicalPath(source)].orEmpty()
        if (names.isEmpty()) return extension
        return when (extension) {
            is ManifestExtension.DeepCopy -> {
                val existing = extension.loadModules.map { it.spaceId }.toSet()
                val added = names.sorted()
                    .filterNot { it in existing }
                    .map { ModuleLoad(spaceId = it, jtsf = "$it.jtsf") }
                ManifestExtension.DeepCopy(loadModules = extension.loadModules + added)
            }
            is ManifestExtension.Alias -> extension
        }
    }

    /**
     * Prepend `(import! &self stdlib)` to an entry program, as the reference interpreter always
     * loads its standard library. It behaves exactly like an import the program wrote itself,
     * executing before anything else the program does.
     *
     * Modules reached through `import!` do not get it (the library would be copied once per
     * module space), nor does a program that already imports the library. The library itself
     * never gets it: a Run above its rules would put each of them behind an ordered-visibility
     * guard that hides them from importing programs.
     */
    private fun withAutomaticStdlibImport(source: ParsedSource): ParsedSource {
        if (!autoImportStdlib) return source
        if (source.getJvmClassName() == STDLIB_MODULE) return source
        if (source.code.any { it.isImportOf(STDLIB_MODULE) }) return source
        val directive = Run(
            Expression(listOf(Symbol("import!"), Symbol("&self"), Symbol(STDLIB_MODULE))),
            position = null,
        )
        return ParsedSource(source.filename, listOf(directive) + source.code)
    }

    private fun Atom.isImportOf(moduleName: String): Boolean {
        val atoms = (this as? Run)?.expression?.atoms ?: return false
        if (atoms.size < 3) return false
        return (atoms[0] as? Symbol)?.name == "import!" && (atoms[2] as? Symbol)?.name == moduleName
    }

    private fun canonicalPath(source: ParsedSource): Path =
        Paths.get(source.filename).toAbsolutePath().normalize()

    /**
     * The imported modules in dependency order — every module after the ones it imports.
     *
     * A depth-first post-order walk over [ModuleCompilationCache.imports] (importer -> imported).
     * Nodes are visited in canonical-path order so the result is reproducible. [ImportResolutionPass]
     * rejects cycles; the `visiting` guard keeps the walk total regardless.
     */
    private fun dependencyOrder(cache: ModuleCompilationCache): List<ParsedSource> {
        val ordered = mutableListOf<ParsedSource>()
        val done = mutableSetOf<Path>()
        val visiting = mutableSetOf<Path>()

        fun visit(path: Path) {
            if (path in done || !visiting.add(path)) return
            cache.imports[path]?.sortedBy { it.toString() }?.forEach { visit(it) }
            visiting.remove(path)
            done.add(path)
            cache.resolved[path]?.let { ordered.add(it) }
        }

        cache.resolved.keys.sortedBy { it.toString() }.forEach { visit(it) }
        return ordered
    }

    private fun createParserFacade(): ParserFacade = AntlrParserFacadeImpl()

    private companion object {
        /** The module name the vendored standard library is compiled and shipped under. */
        const val STDLIB_MODULE = "stdlib"
    }

    private fun writeLinkerTable(programName: String, text: String) {
        val file = File(outputDir + File.separator + "$programName.jctx")
        if (!file.parentFile.exists()) file.parentFile.mkdirs()
        file.writeText(text)
    }

    fun writeResult(result: CompilationResult) {
        val file = File(outputDir + File.separator + "${result.className}.class")
        if (!file.parentFile.exists()) file.parentFile.mkdirs()
        file.writeBytes(result.bytecode)
    }

    private fun dumpIrFiles(sources: List<ParsedSource>) {
        val formatter = TextIrFormatter()
        sources.forEach { source ->
            val irText = formatter.format(source)
            val baseName = source.filename
                .substringAfterLast(File.separatorChar)
                .substringBeforeLast('.')
            val irFile = File(outputDir + File.separator + "$baseName.jir")
            if (!irFile.parentFile.exists()) irFile.parentFile.mkdirs()
            irFile.writeText(irText)
            println("IR dumped: ${irFile.path}")
        }
    }
}
