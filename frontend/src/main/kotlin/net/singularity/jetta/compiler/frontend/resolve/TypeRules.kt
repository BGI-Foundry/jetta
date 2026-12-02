package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter

/**
 * The kind arithmetic over [operands] computes in: Double over Long, as hyperon promotes; an
 * operand of unknown kind ([GroundedType.NUMBER]) makes it unknown. Integers are hyperon's i64,
 * so a Long — except over operands all declared `Int`, which stay Java ints (the interop
 * vocabulary the program chose). An integer literal is a Long.
 */
internal fun widestNumericType(operands: List<Atom>): GroundedType = when {
    operands.any { it.type == GroundedType.NUMBER } -> GroundedType.NUMBER
    operands.any { it.type == GroundedType.DOUBLE } -> GroundedType.DOUBLE
    operands.isNotEmpty() && operands.all { it.type == GroundedType.INT } -> GroundedType.INT
    else -> GroundedType.LONG
}

/**
 * An integer literal is a Long ([GroundedType.LONG], see the parser); where a declared `Int`
 * takes it and the value fits, it is narrowed to an int at compile time. Never widened back:
 * a literal sits in one place, and an `Int` the compiler synthesized keeps its kind.
 */
internal fun narrowIntegerLiteral(atom: Grounded<*>, suggestedType: Atom?) {
    val v = atom.value
    val fits = v is Int || (v is Long && v >= Int.MIN_VALUE && v <= Int.MAX_VALUE)
    if (suggestedType == GroundedType.INT && atom.type == GroundedType.LONG && fits) {
        atom.type = GroundedType.INT
    }
}

/**
 * A comparison of a declared `Int` with an integer literal that fits compares ints: `(< $n 2)`
 * over an Int `$n` does not widen `$n`.
 */
internal fun narrowLiteralToSibling(lhs: Atom, rhs: Atom) {
    if (lhs is Grounded<*> && rhs.type == GroundedType.INT) narrowIntegerLiteral(lhs, GroundedType.INT)
    if (rhs is Grounded<*> && lhs.type == GroundedType.INT) narrowIntegerLiteral(rhs, GroundedType.INT)
}

/**
 * The integer literals a function declared to answer `Int` answers are ints: `(= (foo) 0)`, the
 * arms of an `if`, the elements of a `seq`, a clause body. Retypes the `if`/`seq` they make up,
 * and a lifted result's element lambda, which then narrows its Long to the declared int.
 */
internal fun narrowResultLiterals(atom: Atom) {
    when (atom) {
        is Grounded<*> -> narrowIntegerLiteral(atom, GroundedType.INT)
        is Match -> atom.branches.forEach { narrowResultLiterals(it.body) }
        is Expression -> when (atom.atoms.firstOrNull().operatorName()) {
            Predefined.IF -> if (atom.atoms.size == 4) {
                narrowResultLiterals(atom.atoms[2])
                narrowResultLiterals(atom.atoms[3])
                if (atom.type == GroundedType.LONG &&
                    atom.atoms[2].type == GroundedType.INT && atom.atoms[3].type == GroundedType.INT
                ) atom.type = GroundedType.INT
            }
            // A lifted multivalued result: the last lambda of the lift answers the elements.
            Predefined.MAP_ -> {
                val lambda = atom.arguments().firstOrNull() as? Lambda ?: return
                val arrow = lambda.arrowType ?: return
                if (arrow.types.last() == GroundedType.LONG) {
                    narrowResultLiterals(lambda.body)
                    lambda.arrowType = ArrowType(arrow.types.dropLast(1) + GroundedType.INT)
                    lambda.type = lambda.arrowType
                    atom.type = SeqType(GroundedType.INT, (atom.type as? SeqType)?.position)
                }
            }
            Predefined.SEQ -> {
                atom.arguments().forEach { narrowResultLiterals(it) }
                val seq = atom.type as? SeqType
                if (seq?.elementType == GroundedType.LONG && atom.arguments().all { it.type == GroundedType.INT }) {
                    atom.type = SeqType(GroundedType.INT, seq.position)
                }
            }
            else -> {}
        }
        else -> {}
    }
}

/**
 * Pin still-untyped variable operands of arithmetic to a numeric type, so an untyped
 * `(+ $x $x)` infers `$x: Int`. `+ - *` and `%` take the widest sibling's kind
 * ([widestNumericType]); `div` is Int or Long. Both `.type` and `scope.data` are written, so
 * `Context.refineFunctionArrowTypes` can lift the type onto the parameter.
 */
internal fun inferArithmeticOperandTypes(op: String, operands: List<Atom>, scope: Scope) {
    val numeric = widestNumericType(operands).let {
        if (op == Predefined.DIV && it == GroundedType.DOUBLE) GroundedType.LONG else it
    }
    operands.forEach {
        if (it is Variable && it.type == null) {
            it.type = numeric
            scope.data[it.name] = numeric
        }
    }
}

/**
 * Whether a grounded arithmetic op has a known non-numeric operand (`String`) — an eval-time
 * type error; hyperon yields `(Error <expr> (BadArgType <pos> Number <actual>))`. The caller
 * stamps such a node `ATOM`, where codegen emits the `(Error …)`.
 */
internal fun hasGroundedArithmeticTypeError(operands: List<Atom>): Boolean =
    operands.any { it.type == GroundedType.STRING }

/**
 * Whether an arithmetic operand can never be a number: a bare [Symbol] (`(+ ln 2)`) or a free
 * run variable. hyperon leaves such an application unreduced, so the caller stamps it `ATOM`
 * and codegen quotes it.
 */
internal fun hasUnreducibleArithmeticOperand(operands: List<Atom>, scope: Scope): Boolean =
    operands.any { it is Symbol || isFreeRunVariable(it, scope) }

/**
 * A variable with no binder at all: it occurs in a top-level `!`-run (`__main_N` has no
 * parameters) and is not in scope, so `(> 4 (+ $x 2))` stays unreduced.
 *
 * Restricted to run functions: elsewhere an untyped variable is a parameter or a destructured
 * binding (not in `scope.data` until pinned), which [inferArithmeticOperandTypes] must pin.
 */
private fun isFreeRunVariable(atom: Atom, scope: Scope): Boolean =
    atom is Variable && scope[atom.name] == null &&
        (scope.functionDefinition as? FunctionDefinition)
            ?.name?.startsWith(FunctionRewriter.MAIN) == true

/**
 * An arithmetic form that cannot be computed — `(+ ln 2)`, see [hasUnreducibleArithmeticOperand].
 * An enclosing comparison then stays inert as a whole: `(> 4 (+ ln 2))`. Tested structurally,
 * not by the `ATOM` type, which many comparable operands legitimately have.
 */
internal fun isUnreducibleArithmetic(atom: Atom, scope: Scope): Boolean =
    atom is Expression && arithmeticOpName(atom.atoms.firstOrNull()) != null &&
        hasUnreducibleArithmeticOperand(atom.arguments(), scope)

/** The surface name of an arithmetic head, whether stored as [Special] or [Symbol]. */
private fun arithmeticOpName(head: Atom?): String? =
    head.operatorName()?.takeIf { it in Predefined.ARITHMETIC_OPS }

/**
 * `==`/`!=` are grounded `(-> $t $t Bool)`. Detects a statically known numeric-vs-`String`
 * mismatch, which hyperon reports as `(Error <expr> (BadArgType <pos> Number String))`.
 * Gradual or reference operand types are not flagged.
 */
internal fun hasGroundedComparisonTypeError(lhs: Atom, rhs: Atom): Boolean {
    fun isNumeric(t: Atom?) =
        t == GroundedType.INT || t == GroundedType.LONG || t == GroundedType.DOUBLE || t == GroundedType.NUMBER
    val lt = lhs.type
    val rt = rhs.type
    return (lt == GroundedType.STRING && isNumeric(rt)) ||
        (rt == GroundedType.STRING && isNumeric(lt))
}

/**
 * Infer a function's return type from the result-position types in its body, unifying the
 * branches of an `if`/Match. A self-recursive call still typed Atom/Any/null contributes
 * nothing (least fixpoint), so gcd's `(if (== $b 0) $a (gcd $b (mod $a $b)))` yields Int.
 * Returns the plain body type when no branch is informative.
 */
internal fun inferReturnFromBody(func: FunctionDefinition, ignoreSelfCalls: Boolean = false): Atom? {
    val types = mutableListOf<Atom>()
    collectResultTypes(func.body, func.name, types, ignoreSelfCalls)
    if (types.isEmpty()) return func.body.type
    return types.reduce { acc, t -> unifyType(acc, t) }
}

private fun collectResultTypes(atom: Atom, funcName: String, acc: MutableList<Atom>, ignoreSelfCalls: Boolean) {
    when (atom) {
        is Expression -> {
            val head = atom.atoms.firstOrNull()
            if ((head as? Special)?.value == Predefined.IF && atom.atoms.size == 4) {
                collectResultTypes(atom.atoms[2], funcName, acc, ignoreSelfCalls)
                collectResultTypes(atom.atoms[3], funcName, acc, ignoreSelfCalls)
                return
            }
            val type = atom.type
            val isSelfRecursive = (head as? Symbol)?.name == funcName
            val isUnrefinedTop =
                type == null || type == GroundedType.ATOM || type == GroundedType.ANY
            if (isSelfRecursive && (isUnrefinedTop || ignoreSelfCalls)) return
            type?.let { acc.add(it) }
        }

        is Match -> atom.branches.forEach { collectResultTypes(it.body, funcName, acc, ignoreSelfCalls) }
        else -> atom.type?.let { acc.add(it) }
    }
}

/**
 * A comparison forces both operands to a common type: an untyped variable opposite a concrete
 * grounded type is pinned to it (`(== $m 0)` infers `$m: Int`). Atom-typed operands are left
 * alone, and `(== $x Foo)` propagates nothing.
 */
internal fun propagateComparisonOperandType(lhs: Atom, rhs: Atom, scope: Scope) {
    fun pin(variable: Atom, other: Atom) {
        val t = other.type ?: return
        if (t == GroundedType.ATOM || t == GroundedType.ANY) return
        if (variable is Variable && variable.type == null) {
            variable.type = t
            scope.data[variable.name] = t
        }
    }
    pin(lhs, rhs)
    pin(rhs, lhs)
}

internal fun collectVariableTypes(atom: Atom, result: MutableMap<String, Atom>) {
    when (atom) {
        is Variable -> {
            if (atom.type != null && atom.type != GroundedType.ATOM) {
                result[atom.name] = atom.type!!
            }
        }

        is Expression -> atom.atoms.forEach { collectVariableTypes(it, result) }
        is Match -> atom.branches.forEach { branch ->
            branch.cond?.let { collectVariableTypes(it, result) }
            collectVariableTypes(branch.body, result)
        }

        is Lambda -> {
            atom.params.forEach { collectVariableTypes(it, result) }
            collectVariableTypes(atom.body, result)
        }

        else -> {}
    }
}

/**
 * Try to determine the body type from simple expressions.
 * For Symbol constants (like T, F), the type is Atom.
 */
internal fun inferBodyType(body: Atom): Atom? {
    return when (body) {
        is Symbol -> GroundedType.ATOM
        is Variable -> body.type
        is Expression -> body.type
        else -> null
    }
}

/**
 * For Match bodies, try to find a type from any branch that has a resolved type.
 * Branches with Symbol constants (like T, F) are treated as Atom type.
 */
internal fun inferBodyTypeFromMatch(body: Atom): Atom? {
    if (body !is Match) return null
    for (branch in body.branches) {
        if (branch.body.type != null) return branch.body.type
        // A Symbol constant in a branch body should be Atom type
        if (branch.body is Symbol) return GroundedType.ATOM
        // A Variable with no inferred type defaults to Atom
        if (branch.body is Variable) return GroundedType.ATOM
    }
    // If all branches are match calls returning SeqType, use that
    for (branch in body.branches) {
        if (branch.body is Expression && branch.body.type is SeqType) return branch.body.type
    }
    return null
}

internal fun unifyType(lhsType: Atom?, rhsType: Atom): Atom {
    if (lhsType == null || lhsType == rhsType) return rhsType
    // The join of two numeric kinds: Int ⊑ Long, and an integer beside a float is a number of
    // unknown kind, as is anything beside one.
    if (lhsType.isNumericKind() && rhsType.isNumericKind()) {
        val integral = setOf(GroundedType.INT, GroundedType.LONG)
        return if (lhsType in integral && rhsType in integral) GroundedType.LONG else GroundedType.NUMBER
    }
    return GroundedType.ANY // FIXME: too narrow, please introduce NUMBER
}

private fun Atom.isNumericKind(): Boolean =
    this == GroundedType.INT || this == GroundedType.LONG || this == GroundedType.DOUBLE || this == GroundedType.NUMBER

// The more specific of two element types (Atom/ANY lose to a concrete type); conflicting
// concrete types fall back to unifyType (ANY).
internal fun mostSpecificElementType(a: Atom, b: Atom): Atom = when {
    a == b -> a
    a == GroundedType.ATOM || a == GroundedType.ANY -> b
    b == GroundedType.ATOM || b == GroundedType.ANY -> a
    else -> unifyType(a, b)
}

// True for a `(seq …)` produced by rewriteIf's homogenization of a scalar `if` arm —
// the arm whose element type should be re-pinned to match the other (List) arm.
internal fun Atom.isSeqArtifact(): Boolean =
    this is Expression && atoms.isNotEmpty() &&
            (atoms[0] as? Special)?.value == Predefined.SEQ

/**
 * Whether the enclosing scope's result must be a concrete JVM value that an inert Expression
 * cannot stand in for. Gates the "can not resolve symbol" diagnostic: an undefined head is
 * data in MeTTa, but `(: bar (-> Int)) (= (bar) (foo 1 2))` cannot represent it.
 */
internal fun demandsGroundedResult(scope: Scope): Boolean =
    when (scope.functionDefinition.returnType) {
        GroundedType.INT,
        GroundedType.LONG,
        GroundedType.DOUBLE,
        GroundedType.BOOLEAN,
        GroundedType.STRING -> true

        else -> false
    }
