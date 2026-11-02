package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.messages.CannotResolveSymbolMessage
import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter

internal class ExecutableCallValidator(private val messageCollector: MessageCollector) {
    /**
     * Report unresolved symbol-headed calls in executable position of the generated entry points
     * (`__main`, `__main_*`). User functions are not checked, since symbolic code is legitimate.
     */
    fun validate(source: ParsedSource) {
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
        // Quoted content is data, not executable code.
        if (special.value == Predefined.QUOTE) return
        expression.arguments().forEach { validateExecutableAtom(it) }
    }
}
