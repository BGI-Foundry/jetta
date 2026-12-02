package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.messages.ShadowedByBuiltinMessage

/**
 * Mark `=` rules whose name and arity JeTTa grounds natively: [SymbolTable.resolve] consults
 * the builtins first, so no call site can reach them (the reference stdlib redefines
 * `cdr-atom`, `case`, `collapse`, … this way). Codegen emits no method for them; the rule
 * still reaches the space, so the reflective path is unaffected.
 */
internal fun markDefinitionsShadowedByRuntime(source: ParsedSource, symbols: SymbolTable) {
    source.code.filterIsInstance<FunctionDefinition>().forEach { def ->
        if (def.isShadowedByRuntime()) return@forEach
        val builtin = symbols.systemFunction(def.name) ?: return@forEach
        // Shadowing is per name and arity: a rule `(= (div $x $y $accum) …)` is reachable
        // beside the grounded two-argument `div`.
        if (builtinArity(builtin) != def.params.size) return@forEach
        def.annotations.add(PredefinedAtoms.SHADOWED_BY_RUNTIME)
    }
}

/**
 * How many arguments a builtin takes. Read off the JVM descriptor (its last entry is the
 * return type) rather than the `arrowType`, which is null for some system functions.
 */
internal fun builtinArity(builtin: ResolvedSymbol): Int =
    builtin.jvmMethod.descriptor.parseDescriptor().size - 1

/**
 * The warning for [markDefinitionsShadowedByRuntime], reported separately so it survives
 * `messageCollector.clear()`.
 */
internal fun reportDefinitionsShadowedByRuntime(source: ParsedSource, messageCollector: MessageCollector) {
    source.code.filterIsInstance<FunctionDefinition>()
        .filter { it.isShadowedByRuntime() }
        .forEach { messageCollector.add(ShadowedByBuiltinMessage(it.name, it.position)) }
}

/**
 * Walk the entire IR tree and default any remaining null types to Atom.
 * In MeTTa, untyped values are dynamically typed — Atom on the JVM.
 * This guarantees the backend never sees null types.
 */
internal fun defaultUntypedToAtom(source: ParsedSource) {
    source.code.forEach { defaultUntypedToAtom(it) }
}

private fun defaultUntypedToAtom(atom: Atom) {
    when (atom) {
        is FunctionDefinition -> {
            atom.params.forEach { it.type = it.type ?: GroundedType.ATOM }
            defaultUntypedToAtom(atom.body)
            // As for Lambda below: build a missing arrowType from the defaulted params and
            // body; the backend requires one.
            if (atom.arrowType == null) {
                val paramTypes = atom.params.map { it.type!! }
                val returnType = atom.body.type ?: GroundedType.ATOM
                atom.arrowType = ArrowType(paramTypes + returnType)
            }
        }

        is Lambda -> {
            atom.params.forEach { it.type = it.type ?: GroundedType.ATOM }
            if (atom.arrowType == null) {
                val paramTypes = atom.params.map { it.type!! }
                val returnType = atom.body.type ?: GroundedType.ATOM
                atom.arrowType = ArrowType(paramTypes + returnType)
            }
            atom.type = atom.type ?: atom.arrowType
            defaultUntypedToAtom(atom.body)
        }

        is Expression -> {
            atom.atoms.forEach { defaultUntypedToAtom(it) }
            atom.type = atom.type ?: GroundedType.ATOM
        }

        is Variable -> {
            atom.type = atom.type ?: GroundedType.ATOM
        }

        is Match -> {
            atom.branches.forEach { branch ->
                branch.cond?.let { defaultUntypedToAtom(it) }
                defaultUntypedToAtom(branch.body)
            }
        }

        is Symbol -> {
            atom.type = atom.type ?: GroundedType.ATOM
        }

        else -> { /* Grounded literals, etc. — already typed */
        }
    }
}
