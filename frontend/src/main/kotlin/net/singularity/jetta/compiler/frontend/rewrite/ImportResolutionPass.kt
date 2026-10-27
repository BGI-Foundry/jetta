package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ParserFacade
import net.singularity.jetta.compiler.frontend.Source
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Run
import net.singularity.jetta.compiler.frontend.ir.SourcePosition
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.rewrite.messages.CyclicImportMessage
import net.singularity.jetta.compiler.frontend.rewrite.messages.InvalidModuleNameMessage
import net.singularity.jetta.compiler.frontend.rewrite.messages.MissingModuleMessage
import java.nio.file.Files
import java.nio.file.Path
import java.nio.file.Paths

/**
 * Compile-time pass that makes the modules named by top-level `(import! <space> <module>)` Runs
 * available to the compiler.
 *
 * For each such Run the pass:
 *   - Links the module if [PrecompiledModuleResolver] has it already compiled (no source is read).
 *   - Otherwise resolves `<module>` to a sibling `.metta`, parses it and processes it recursively,
 *     storing the result in [cache] for the compiler's queue.
 *   - Keeps the `import!` Run itself: the import executes at runtime, in program order.
 *
 * Cycles surface a [CyclicImportMessage]; unreadable targets a [MissingModuleMessage]; names not
 * matching `[A-Za-z0-9_-]+` an [InvalidModuleNameMessage]. Errors do not abort the pass, so
 * multiple problems in one source are reported together.
 */
class ImportResolutionPass(
    private val parser: ParserFacade,
    private val cache: ModuleCompilationCache,
    private val messageCollector: MessageCollector,
    /** Consulted before the module's source: a module already compiled is LINKED, not rebuilt. */
    private val precompiled: PrecompiledModuleResolver = PrecompiledModuleResolver.NONE,
) {
    private val moduleNamePattern = Regex("^[A-Za-z0-9_-]+$")

    private companion object {
        const val SELF = "&self"
    }

    /** Resolve all imports reachable from [source]. Each `import!` Run is kept and followed by
     * the `!`-Runs the imported module executes at load time. On a cache hit, an error or a
     * cycle nothing is spliced (import-time effects fire once). The module's declarations are
     * not copied here; they live in [cache].`resolved`. */
    fun resolve(source: ParsedSource, sourcePath: Path): ParsedSource {
        val survivors = mutableListOf<Atom>()
        for (atom in source.code) {
            val request = matchImport(atom)
            if (request == null) {
                survivors.add(atom)
                continue
            }
            // Imports are runtime-ordered, as in hyperon: the `(import! …)` Run is kept and
            // copies the module's atoms into the target space when it executes. The module's
            // own `!`-Runs follow it, so they run once, after its atoms are in place.
            val splicedRuns = ensureModuleCompiled(request, sourcePath)
            survivors.add(atom)
            survivors.addAll(splicedRuns)
        }
        return ParsedSource(source.filename, survivors)
    }

    /** Detect a top-level `(import! <space> <module>)` form. Returns null otherwise. */
    private fun matchImport(atom: Atom): ImportRequest? {
        if (atom !is Run) return null
        val expr = atom.expression
        val atoms = expr.atoms
        if (atoms.size < 3) return null
        val head = atoms[0] as? Symbol ?: return null
        if (head.name != "import!") return null
        return ImportRequest(
            spaceRef = atoms[1],
            moduleAtom = atoms[2],
            position = atom.position,
        )
    }

    /**
     * Ensure the module named by one `(import! <space> <name>)` request is compiled and its
     * import edge recorded, and return the module's own `!`-Runs to splice after the import
     * directive (empty on a diamond cache hit or error — load-time effects fire once). The
     * edge drives two things: the module is listed in the importer's manifest and loaded at
     * `init` under `SpaceId.FromModule(name)`, ready for the runtime `import!` to copy its
     * atoms into the target space. The `<space>` reference itself is NOT inspected here — it
     * is carried by the surviving `(import! …)` Run and resolved at runtime — so `&self`,
     * `&kb`, `&m`, … are all handled uniformly. Errors are reported via [messageCollector];
     * the caller continues so multiple problems surface together.
     */
    private fun ensureModuleCompiled(req: ImportRequest, importerPath: Path): List<Run> {
        // 1. Validate module name.
        val moduleSym = req.moduleAtom as? Symbol
        if (moduleSym == null) {
            messageCollector.add(InvalidModuleNameMessage(req.moduleAtom.toString(), req.position))
            return emptyList()
        }
        val moduleName = moduleSym.name
        if (!moduleNamePattern.matches(moduleName)) {
            messageCollector.add(InvalidModuleNameMessage(moduleName, req.position))
            return emptyList()
        }

        // 2. Already compiled? Then link it from its interface and `.jtsf`; no source is read.
        //    Precedence (mirrored by `JettaProgram.loadModuleSpace` at runtime): explicitly given
        //    artifacts, then the module's source next to the importer, then a module shipped
        //    with the compiler.
        //    A linked module splices no `!`-runs: they live in its own `__main`, which this
        //    program does not call.
        val alreadyCompiled = precompiled.find(moduleName)
        if (alreadyCompiled != null && alreadyCompiled.overridesSource) {
            return linkModule(alreadyCompiled, importerPath)
        }

        // 3. Resolve to a canonical sibling path.
        val parent = importerPath.toAbsolutePath().normalize().parent ?: Paths.get(".").toAbsolutePath()
        val targetPath = parent.resolve("$moduleName.metta").toAbsolutePath().normalize()
        val canonicalImporter = importerPath.toAbsolutePath().normalize()

        // 4. Cycle?
        if (targetPath in cache.resolving) {
            messageCollector.add(
                CyclicImportMessage(importerPath.toString(), targetPath.toString(), req.position)
            )
            return emptyList()
        }

        // 5. Already resolved (diamond)? Record the edge and stop — the module is compiled
        //    exactly once and its load-time runs fired on first import.
        if (targetPath in cache.resolved) {
            cache.imports.getOrPut(canonicalImporter) { mutableSetOf() }.add(targetPath)
            return emptyList()
        }

        // 6. Read + parse + recurse — or, with no source to read, link a shipped module.
        if (!Files.isRegularFile(targetPath)) {
            if (alreadyCompiled != null) return linkModule(alreadyCompiled, importerPath)
            messageCollector.add(MissingModuleMessage(moduleName, targetPath.toString(), req.position))
            return emptyList()
        }
        val text = try {
            Files.readString(targetPath)
        } catch (_: Throwable) {
            messageCollector.add(MissingModuleMessage(moduleName, targetPath.toString(), req.position))
            return emptyList()
        }

        cache.resolving.add(targetPath)
        try {
            val parsed = parser.parse(Source(targetPath.toString(), text), messageCollector)
            val resolved = resolve(parsed, targetPath)
            cache.resolved[targetPath] = resolved
            cache.imports.getOrPut(canonicalImporter) { mutableSetOf() }.add(targetPath)
            // Clone each Run so the importer and the module's own __main hold distinct
            // instances (they share `id` and per-owner mutable IR fields otherwise), and rebind
            // `&self` to the module's own space: a module's load-time effects belong to it.
            // Runs spliced from a deeper module were already rebound by that module's resolve.
            return resolved.code.filterIsInstance<Run>()
                .map { Run(rebindSelf(it.expression, moduleName) as Expression, it.position) }
        } finally {
            cache.resolving.remove(targetPath)
        }
    }

    /**
     * Record [module] as linked and note the edge, so the compiler registers its interface and
     * atoms and the importer's manifest lists it for the runtime to load. Returns no spliced runs.
     */
    private fun linkModule(module: PrecompiledModule, importerPath: Path): List<Run> {
        cache.precompiled[module.name] = module
        cache.precompiledImports
            .getOrPut(importerPath.toAbsolutePath().normalize()) { mutableSetOf() }
            .add(module.name)
        return emptyList()
    }

    /** Replace every `&self` reference in [atom] with [moduleName], the module's own space. */
    private fun rebindSelf(atom: Atom, moduleName: String): Atom = when {
        atom is Symbol && atom.name == SELF -> Symbol(moduleName, atom.position)
        atom is Expression -> Expression(
            atoms = atom.atoms.map { rebindSelf(it, moduleName) },
            position = atom.position,
        )
        else -> atom
    }

    private data class ImportRequest(
        val spaceRef: Atom,
        val moduleAtom: Atom,
        val position: SourcePosition?,
    )
}
