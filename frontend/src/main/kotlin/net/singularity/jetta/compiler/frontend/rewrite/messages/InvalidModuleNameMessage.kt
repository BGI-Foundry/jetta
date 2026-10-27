package net.singularity.jetta.compiler.frontend.rewrite.messages

import net.singularity.jetta.compiler.frontend.Message
import net.singularity.jetta.compiler.frontend.MessageLevel
import net.singularity.jetta.compiler.frontend.ir.SourcePosition

/**
 * Surfaced when an `import!` form names a module with characters outside
 * `[A-Za-z0-9_-]+`. Only sibling-relative names are supported; hierarchical
 * paths and traversal segments are rejected.
 */
class InvalidModuleNameMessage(
    val moduleName: String,
    override val position: SourcePosition?,
) : Message {
    override val level: MessageLevel = MessageLevel.ERROR
}
