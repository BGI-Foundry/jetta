package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * The parameter positions of a `(-> T1 T2 … R)` declaration written literally as `Atom`. Only a
 * flat arrow is inspected: a nested `(-> …)` parameter is a function value, not a term to hold
 * unreduced. `%Undefined%` is deliberately NOT included — it is the gradual wildcard, and its
 * argument is an ordinary value.
 */
internal fun literalAtomIndices(declaration: Atom, metaType: String = "Atom"): Set<Int> {
    val types = arrowTypes(declaration) ?: return emptySet()
    // drop the arrow itself and the result type
    val params = types.drop(1).dropLast(1)
    // The surface spelling, as `asType()` matches it below — `GroundedType`'s own name is private.
    return params.indices.filter { (params[it] as? Symbol)?.name == metaType }.toSet()
}

/** Whether a `(-> …)` declaration writes its result type literally as `Atom`. */
internal fun declaresAtomResult(declaration: Atom): Boolean =
    (arrowTypes(declaration)?.takeIf { it.size >= 2 }?.last() as? Symbol)?.name == "Atom"

private fun arrowTypes(declaration: Atom): List<Atom>? {
    val types = (declaration as? Expression)?.atoms ?: return null
    if ((types.firstOrNull() as? Symbol)?.name != Predefined.ARROW &&
        (types.firstOrNull() as? Special)?.value != Predefined.ARROW
    ) return null
    return types
}

/** A `(-> …)` type expression as an [ArrowType], with nested function types folded in. */
internal fun mkArrow(expression: Expression): Atom {
    val components = expression.atoms.drop(1).map {
        when {
            // A nested arrow is a function type and folds into an inner `ArrowType`. Any other
            // parenthesised type — `($F $a)`, `(Pair $a $b)` — is a type application, left for
            // `asType` to erase to `Atom`; it must not be read as a function type.
            it is Expression && it.isArrow() -> mkArrow(it)
            else -> it
        }
    }
    // `(->)` — an arrow with no components — is hyperon's unit type, e.g.
    // `(: add-atoms (-> SpaceType Expression (->)))`; not a function type. It maps to ATOM
    // rather than UNIT, like `println!`: the unit value is the expression `()`, and a void
    // return cannot be bound by a `let`.
    if (components.isEmpty()) return GroundedType.ATOM
    return ArrowType(components)
}

/** Whether this type-position expression is a function type `(-> …)` rather than a type
 *  application like `($F $a)`. */
private fun Expression.isArrow(): Boolean =
    atoms.firstOrNull().let { it is Special && it.value == Predefined.ARROW }

/**
 * Lower a type-position atom to a [GroundedType] / [ArrowType]. Everything that isn't a
 * known ground type — user types (`Either`, `Pair $a $b`), `%Undefined%`, type variables —
 * erases to [GroundedType.ATOM], i.e. `Object` on the JVM.
 */
internal fun Atom.asType(): Atom =
    when (this) {
        is Symbol -> when (name) {
            "Int" -> GroundedType.INT
            "Long" -> GroundedType.LONG
            "Double" -> GroundedType.DOUBLE
            "Number" -> GroundedType.NUMBER
            "Boolean", "Bool" -> GroundedType.BOOLEAN
            "String" -> GroundedType.STRING
            "Unit" -> GroundedType.UNIT
            "Atom" -> GroundedType.ATOM
            "Any" -> GroundedType.ANY
            "Expression" -> GroundedType.EXPRESSION
            "List" -> GroundedType.LIST
            "Nothing" -> GroundedType.NOTHING
            "Space" -> GroundedType.SPACE
            else -> GroundedType.ATOM
        }
        is ArrowType -> ArrowType(types = types.map { it.asType() })
        is Variable -> GroundedType.ATOM
        is Expression -> GroundedType.ATOM
        else -> GroundedType.ATOM
    }
