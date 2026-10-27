package net.singularity.jetta.compiler.storage

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.resolve.getJvmClassName
import net.singularity.jetta.compiler.frontend.rewrite.ModuleCompilationCache
import net.singularity.jetta.runtime.space.ManifestExtension
import net.singularity.jetta.runtime.space.ModuleLoad
import net.singularity.jetta.runtime.space.Space
import net.singularity.jetta.runtime.space.SpaceImpl
import java.nio.file.Path
import java.nio.file.Paths

/**
 * The default strategy: each module's serialized space holds only its own top-level atoms.
 *
 * `import!` is a runtime, order-sensitive copy (`JettaProgram.import!`), as hyperon's
 * `match &self` requires: a `match` before an `import!` must not see the imported atoms.
 * [manifestExtensionFor] lists every reachable module so `init` loads its `.jtsf` for that
 * copy. Atom instances may be shared (the IR is immutable), but each space is a fresh
 * container so runtime mutations stay isolated.
 */
object DeepCopyStrategy : StorageStrategy {
    override val kind: String = "deep-copy"

    override fun computeSpaces(
        userSources: List<ParsedSource>,
        cache: ModuleCompilationCache,
        atomsBySource: Map<ParsedSource, List<Expression>>,
        importsBySource: Map<ParsedSource, Set<Path>>,
    ): Map<ParsedSource, Space> {
        val spaces = mutableMapOf<ParsedSource, Space>()

        // Imported-only modules need their own .jtsf too, for the runtime copy.
        val allSources = (userSources + cache.resolved.values).toSet()
        for (source in allSources) {
            val space = SpaceImpl()
            atomsBySource[source].orEmpty().forEach(space::add)
            spaces[source] = space
        }
        return spaces
    }

    override fun manifestExtensionFor(
        source: ParsedSource,
        cache: ModuleCompilationCache,
        importsBySource: Map<ParsedSource, Set<Path>>,
    ): ManifestExtension {
        val byPath: Map<Path, ParsedSource> = cache.resolved
        val seen = mutableSetOf<Path>()
        val ordered = mutableListOf<ParsedSource>()
        val queue = ArrayDeque<ParsedSource>()
        importsBySource[source].orEmpty().forEach { queue.add(byPath[it] ?: return@forEach) }
        while (queue.isNotEmpty()) {
            val current = queue.removeFirst()
            val currentPath = canonicalPath(current)
            if (!seen.add(currentPath)) continue
            ordered.add(current)
            importsBySource[current].orEmpty().forEach { importedPath ->
                byPath[importedPath]?.let { queue.add(it) }
            }
        }
        val moduleLoads = ordered.map { module ->
            val name = module.getJvmClassName().substringAfterLast('/')
            ModuleLoad(spaceId = name, jtsf = "$name.jtsf")
        }
        return ManifestExtension.DeepCopy(loadModules = moduleLoads)
    }

    private fun canonicalPath(source: ParsedSource): Path =
        Paths.get(source.filename).toAbsolutePath().normalize()
}
