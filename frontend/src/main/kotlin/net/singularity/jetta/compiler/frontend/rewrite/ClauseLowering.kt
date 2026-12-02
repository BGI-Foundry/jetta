package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Whether a clause pattern binds every argument to a distinct variable, so a single such clause
 * compiles to a direct call. A constant needs a guard, and so does a non-linear pattern, which
 * repeats a variable across argument positions (`(= (eq $x $x) T)`) and matches only when those
 * positions are equal: both go through the guarded [Match] path.
 */
internal fun isPlainClause(pattern: Expression): Boolean {
    val args = pattern.atoms.drop(1)
    if (args.any { it !is Variable }) return false
    val names = args.map { (it as Variable).name }
    return names.size == names.toSet().size
}

/** The formal parameters `var0`, `var1`, … of a function compiled to a [Match] over [pattern]'s shape. */
internal fun mkFormalParams(pattern: Expression): List<Variable> {
    var count = 0
    return pattern.atoms.drop(1).map { Variable(mkParamName(count++)) }
}

private fun mkParamName(index: Int) = "var${index}"

/**
 * The body of the [branchIndex]-th clause `(= [pattern] [value])` as a [MatchBranch] body: pattern
 * variables renamed to the formal parameters, those nested in a sub-pattern to destructured locals
 * (returned alongside), and body-only variables alpha-renamed per branch.
 */
internal fun lowerClauseBody(
    pattern: Expression,
    value: Atom,
    branchIndex: Int,
): Pair<Atom, List<DestructureBinding>> {
    val changeVariables = ChangeVariables()
    val destructuredBindings = mutableListOf<DestructureBinding>()

    if (!value.hasVariable()) return value to emptyList()
    pattern.atoms.drop(1).forEachIndexed { index, atom ->
        when (atom) {
            is Variable -> {
                changeVariables[atom.name] = mkParamName(index)
            }
            is Expression -> {
                collectNestedVariables(atom, index, intArrayOf(), destructuredBindings, changeVariables)
            }
            else -> { /* constant — nothing to rename */ }
        }
    }
    // Alpha-rename body-only variables with a per-branch suffix. The Matcher keys bindings
    // by NAME, so a `$y` bound in one clause would otherwise leak into a sibling clause's
    // free `$y`. Pattern variables keep their names: they are the call interface, bindings
    // a caller passes in and reads back (`$x` in `(deduce (… $x))`).
    val bodyVars = mutableSetOf<String>()
    value.collectVariableNamesInto(bodyVars)
    bodyVars.forEach { name ->
        if (!changeVariables.contains(name)) {
            changeVariables[name] = "${name}__c$branchIndex"
        }
    }
    return changeVariables.rewriteAtom(value) to destructuredBindings
}

/**
 * The guard of a clause over [params]: an equality per constant argument of [pattern], and one
 * between the two positions of a repeated variable. Null when nothing needs guarding.
 */
internal fun mkCond(params: List<Variable>, pattern: Expression): Expression? {
    val cond = mutableListOf<Expression>()
    if (pattern.atoms.size == 1) return null
    // Track the first param a pattern variable bound to, so a repeated variable
    // (`(eq $x $x)`) emits an equality guard between the two argument positions.
    val seenVars = mutableMapOf<String, Variable>()
    params.zip(pattern.atoms.drop(1)).forEach { (variable, atom) ->
        when (atom) {
            is Grounded<*>, is Symbol, is Expression -> {
                cond.add(Expression(Special(Predefined.COND_EQ), variable, atom, position = pattern.position))
            }
            is Variable -> {
                val first = seenVars[atom.name]
                if (first != null) {
                    cond.add(Expression(Special(Predefined.COND_EQ), first, variable, position = pattern.position))
                } else {
                    seenVars[atom.name] = variable
                }
            }
            else -> { /* nothing to guard */ }
        }
    }
    if (cond.isEmpty()) return null
    var result: Expression = cond[0]
    cond.drop(1).forEach {
        result = Expression(Special(Predefined.AND), result, it)
    }
    return result
}

/**
 * Recursively collects variables from a nested pattern expression,
 * recording their extraction paths relative to the formal parameter.
 *
 * For `(And $a $b)` with paramIndex=0:
 *   $a -> DestructureBinding("a", 0, [1])
 *   $b -> DestructureBinding("b", 0, [2])
 *
 * For `(And (Pair $x $y) $b)` with paramIndex=0:
 *   $x -> DestructureBinding("x", 0, [1, 1])
 *   $y -> DestructureBinding("y", 0, [1, 2])
 *   $b -> DestructureBinding("b", 0, [2])
 */
private fun collectNestedVariables(
    atom: Atom,
    paramIndex: Int,
    currentPath: IntArray,
    bindings: MutableList<DestructureBinding>,
    changeVariables: ChangeVariables
) {
    when (atom) {
        is Variable -> {
            bindings.add(DestructureBinding(atom.name, paramIndex, currentPath.copyOf()))
            val syntheticName = "destr_${paramIndex}_${currentPath.joinToString("_")}"
            changeVariables[atom.name] = syntheticName
        }
        is Expression -> {
            atom.atoms.forEachIndexed { index, child ->
                collectNestedVariables(
                    child,
                    paramIndex,
                    currentPath + index,
                    bindings,
                    changeVariables
                )
            }
        }
        else -> { /* Symbol, Grounded — nothing to collect */ }
    }
}

private class ChangeVariables {
    val changeVariables = mutableMapOf<String, String>()

    private fun rewriteExpression(expression: Expression): Atom =
        expression.copy(atoms = expression.atoms.map(::rewriteAtom))

    private fun rewriteLambda(lambda: Lambda): Atom =
        lambda.copy(body = rewriteAtom(lambda.body))

    fun rewriteAtom(atom: Atom): Atom =
        when (atom) {
            is Variable -> {
                val newName = changeVariables[atom.name]
                if (newName != null) Variable(newName) else atom
            }
            is Expression -> rewriteExpression(atom)
            is Lambda -> rewriteLambda(atom)
            else -> atom
        }

    operator fun set(name: String, newName: String) {
        changeVariables[name] = newName
    }

    fun contains(name: String): Boolean = changeVariables.containsKey(name)
}
