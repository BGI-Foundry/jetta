package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.resolve.Context

/**
 * The rewriter chain every compilation path runs before resolution: [FunctionRewriter] →
 * [LetRewriter] → [LambdaRewriter]. [FunctionRewriter] writes the source's rules and facts into
 * [context]'s space and, when [ownAtoms] is given, records the source's own atoms there too.
 */
fun preResolutionRewriter(
    context: Context,
    messageCollector: MessageCollector,
    ownAtoms: MutableList<Expression>? = null,
): Rewriter = CompositeRewriter().apply {
    add {
        FunctionRewriter(
            messageCollector, context.getSpace(), ownAtoms,
            isReducibleName = { context.resolve(it) != null },
            inertParamsOf = context::inertParamsOf,
            termParamsOf = context::termParamsOf,
            isShadowedByRuntime = context::isShadowedByRuntime,
        )
    }
    add { LetRewriter() }
    add { LambdaRewriter(messageCollector) }
}
