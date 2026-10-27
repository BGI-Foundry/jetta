package net.singularity.jetta.runtime.space

import java.util.UUID

/**
 * Stable identity of a `Space` instance, independent of any filesystem path.
 *
 * Identities appear in bytecode (as [SpaceId.FromModule.name]) and on-disk artefacts, so they
 * must be portable across machines; filesystem paths are deliberately not part of them.
 */
sealed class SpaceId {
    /**
     * A space derived from a source module.
     *
     * `name` is a stable, machine-portable string — typically the module file's basename
     * without extension. Two modules with the same name resolve to the same id.
     */
    data class FromModule(val name: String) : SpaceId()

    /**
     * A space created at runtime with no source-module backing. Not produced by the
     * current pipeline.
     */
    data class Synthetic(val uuid: UUID) : SpaceId()

    /**
     * The single sentinel id for unit tests, the REPL, or any transient context where the
     * space isn't owned by a named module.
     */
    data object Anonymous : SpaceId()
}
