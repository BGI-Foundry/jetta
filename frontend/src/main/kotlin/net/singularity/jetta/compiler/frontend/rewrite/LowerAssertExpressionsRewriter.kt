package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Post-resolve assertion-specific lowering.
 *
 * Rules:
 * - assertEqualToResult(actual, expected):
 *     expected is already quoted by FunctionRewriter
 *     actual is quoted here only if it is symbolic data
 *
 * - assertEqual(actual, expected):
 *     expected is quoted here only if it is symbolic data
 */
class LowerAssertExpressionsRewriter : Rewriter {
    override fun rewrite(source: ParsedSource): ParsedSource {
        val result = source.code.map { atom ->
            val def = atom as FunctionDefinition
            def.copy(body = rewriteAtom(def.body))
        }
        return ParsedSource(source.filename, result)
    }

    private fun rewriteAtom(atom: Atom): Atom =
        when (atom) {
            is Expression -> rewriteExpression(atom)
            is Lambda -> atom.copy(body = rewriteAtom(atom.body))
            is Match -> atom.copy(
                branches = atom.branches.map { branch ->
                    branch.copy(
                        cond = branch.cond?.let { rewriteAtom(it) as Expression },
                        body = rewriteAtom(branch.body)
                    )
                }
            )
            else -> atom
        }

    private fun rewriteExpression(expression: Expression): Atom {
        val rewrittenAtoms = expression.atoms.map { rewriteAtom(it) }
        val rewritten = expression.copy(atoms = rewrittenAtoms)

        val head = rewritten.atoms.firstOrNull() as? Symbol ?: return rewritten
        if (rewritten.atoms.size != 3) return rewritten

        return when (head.name) {
            "assertEqualToResult" -> lowerAssertEqualToResult(rewritten)
            "assertEqual" -> lowerAssertEqual(rewritten)
            else -> rewritten
        }
    }

    private fun lowerAssertEqualToResult(expression: Expression): Expression {
        val actual = expression.atoms[1]
        val expected = expression.atoms[2]

        val expectedQuoted =
            expected is Expression && expected.atoms.firstOrNull().isQuoteHead()
        val actualAlreadyQuoted =
            actual is Expression && actual.atoms.firstOrNull().isQuoteHead()

        if (!expectedQuoted || actualAlreadyQuoted) return expression
        if (actual !is Expression) return expression
        if (!shouldQuoteAsSymbolicData(actual)) return expression
        // An unresolved-head application whose argument is a grounded type error
        // (`(f (+ 5 "S"))`) is not pure data: left live, codegen surfaces the argument's
        // `(Error …)`. Only the actual is checked; the expected is quoted data.
        if (hasReducibleGroundedError(actual)) return expression
        // Likewise for computable grounded arithmetic: hyperon reduces the arguments of an
        // inert application, so `(ln (+ 2 2))` yields `(ln 4)`.
        if (hasReducibleGroundedArithmetic(actual)) return expression

        return expression.copy(
            atoms = listOf(
                expression.atoms[0],
                Expression(PredefinedAtoms.QUOTE, actual, position = actual.position),
                expected
            )
        )
    }

    private fun lowerAssertEqual(expression: Expression): Expression {
        val actual = expression.atoms[1]
        val expected = expression.atoms[2]

        val expectedAlreadyQuoted =
            expected is Expression && expected.atoms.firstOrNull().isQuoteHead()

        if (expectedAlreadyQuoted) return expression
        if (expected !is Expression) return expression
        if (!shouldQuoteAsSymbolicData(expected)) return expression

        return expression.copy(
            atoms = listOf(
                expression.atoms[0],
                actual,
                Expression(PredefinedAtoms.QUOTE, expected, position = expected.position)
            )
        )
    }

    /** The atom at the bottom of a chain of expression heads: `adder` for `(adder 1)` in `((adder 1) 2)`. */
    private fun innermostHead(atom: Atom): Atom? {
        var a: Atom = atom
        while (a is Expression) a = a.atoms.firstOrNull() ?: return null
        return a
    }

    private fun shouldQuoteAsSymbolicData(expression: Expression): Boolean {
        if (expression.atoms.isEmpty()) return true

        return when (val head = expression.atoms[0]) {
            // An Expression head is symbolic data (`((5 (+ 5 1)))`), except two forms of code: an
            // applied lambda, what `(let …)` desugars to; and a curried application
            // `((adder 1) 2)`, a chain of heads ending in a symbol, which codegen dispatches
            // through the space — a rule `(= ((adder $x) $y) …)` rewrites it, and a term no rule
            // matches (`((mortal Plato) proven-by …)`) comes back as written.
            is Expression -> head.atoms.firstOrNull() !is Lambda && innermostHead(head) !is Symbol
            is Symbol -> expression.resolved == null
            else -> false
        }
    }

    /**
     * Whether a direct argument of [expression] is a statically known grounded type error — a
     * `+`/`-`/`*` or `==`/`!=` sub-expression with a `String` operand. Mirrors the backend's
     * `firstStaticArgError`.
     */
    private fun hasReducibleGroundedError(expression: Expression): Boolean =
        expression.atoms.drop(1).any { arg ->
            arg is Expression && arg.atoms.firstOrNull().operatorName() in GROUNDED_ERROR_OPS &&
                arg.atoms.drop(1).any { it.type == GroundedType.STRING }
        }

    /**
     * Whether a direct argument of [expression] is grounded arithmetic that can actually be
     * computed — every operand numeric, as in `(ln (+ 2 2))`; `(+ ln 2)` stays inert. Checks the
     * operands, not the node's own type, which inside quoted data is always `ATOM`.
     */
    private fun hasReducibleGroundedArithmetic(expression: Expression): Boolean =
        expression.atoms.drop(1).any { arg ->
            if (arg !is Expression) return@any false
            val operands = arg.atoms.drop(1)
            arg.atoms.firstOrNull().operatorName() in Predefined.ARITHMETIC_OPS &&
                operands.isNotEmpty() && operands.all { it.type in NUMERIC_TYPES }
        }

    companion object {
        private val GROUNDED_ERROR_OPS = setOf(
            Predefined.PLUS, Predefined.MINUS, Predefined.TIMES,
            Predefined.COND_EQ, Predefined.COND_NEQ,
        )

        private val NUMERIC_TYPES = setOf<Atom>(
            GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE, GroundedType.NUMBER,
        )
    }
}