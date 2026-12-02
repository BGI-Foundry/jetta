package net.singularity.jetta.compiler.storage

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.rewrite.ModuleCompilationCache
import net.singularity.jetta.runtime.space.ManifestExtension
import net.singularity.jetta.runtime.space.Space
import java.nio.file.Path

/**
 * Compile-time pluggable storage shape.
 *
 * The shipping strategy is [DeepCopyStrategy]: one `.jtsf` per module holding only its own
 * atoms, with `import!` copying at run time. [AliasStrategy] is a placeholder for an
 * alternative.
 *
 * The runtime counterpart is `JettaProgram.init`, which reads `manifest.kind` and acts on
 * the strategy-specific `ManifestExtension`.
 */
sealed interface StorageStrategy {
    /** Identifier persisted in the manifest so `init` knows which loader to dispatch. */
    val kind: String

    /**
     * Produce a ready-to-serialize [Space] for every compiled source, user entries and
     * imported modules alike.
     *  - [userSources]: the entry programs
     *  - [cache]: the ImportResolutionPass cache (knows transitive imports)
     *  - [atomsBySource]: each source's own top-level facts
     *  - [importsBySource]: for each source, the canonical paths it directly imports
     */
    fun computeSpaces(
        userSources: List<ParsedSource>,
        cache: ModuleCompilationCache,
        atomsBySource: Map<ParsedSource, List<Expression>>,
        importsBySource: Map<ParsedSource, Set<Path>>,
    ): Map<ParsedSource, Space>

    /**
     * Build the manifest extension for [source]. For DeepCopy this lists every
     * transitively-imported module so the runtime can pre-load their `.jtsf` blobs.
     */
    fun manifestExtensionFor(
        source: ParsedSource,
        cache: ModuleCompilationCache,
        importsBySource: Map<ParsedSource, Set<Path>>,
    ): ManifestExtension
}
