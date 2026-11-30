package net.singularity.jetta.compiler.frontend.resolve

import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.messages.CannotResolveSymbolMessage
import net.singularity.jetta.compiler.logger.Logger
import kotlin.collections.component1
import kotlin.collections.component2

/**
 * Infers the types of the nodes an untyped function's body left open, from what its callees
 * declare and from the operators applied to them, writing what it learns about a variable into
 * its [Scope]. Driven to a fixpoint by `Context.typeInferenceLoop`.
 */
internal class TypeInferrer(
    private val symbols: SymbolTable,
    private val messageCollector: MessageCollector,
    /** Whether a `==` is a clause cond's structural pattern test — see `Context.clausePatternTests`. */
    private val isClausePatternTest: (Expression) -> Boolean = { false },
) {
    private val logger = Logger.getLogger(TypeInferrer::class.java)

    fun inferType(atom: Atom, scope: Scope, suggestedType: Atom? = null) {
        logger.trace { "Infer type for atom $atom" }
        when (atom) {
            is Expression -> inferTypeForExpression(atom, scope)
            is Variable -> {
                scope.data[atom.name]?.let {
                    atom.type = it
                }
            }

            is Grounded<*> -> {
                if (atom.type == null) atom.type = when (atom.value) {
                    is Int -> GroundedType.INT
                    is Double -> GroundedType.DOUBLE
                    is Boolean -> GroundedType.BOOLEAN
                    else -> GroundedType.ATOM
                }
            }

            is Symbol -> {
                // Plain symbol constants (e.g., T, F) — type is Atom
                atom.type = atom.type ?: GroundedType.ATOM
            }

            else -> TODO("atom=$atom")
        }
    }

    private fun inferTypeForExpression(expression: Expression, scope: Scope) {
        logger.trace { "Infer type for expression: $expression" }
        if (expression.atoms.isEmpty()) {
            expression.type = GroundedType.ATOM
            return
        }
        when (val atom = expression.atoms[0]) {
            is Symbol -> {
                val functionName = atom.name
                val resolvedSymbol = symbols.resolve(functionName)
                if (resolvedSymbol != null) {
                    expression.arguments().zip(resolvedSymbol.paramTypes())
                        .forEach { (arg, type) ->
                            when (arg) {
                                is Variable -> {
                                    // TODO: check previous value
                                    // A meta-type is a check where the value arrives, not an
                                    // inference: `(= (f $n) (next $n))` takes any `$n`.
                                    if (type != GroundedType.EXPRESSION) scope.data[arg.name] = type
                                }

                                is Grounded<*> -> {
                                    // A mismatched literal is left for the resolve pass to
                                    // box or report.
                                }

                                is Expression -> inferTypeForExpression(arg, scope)

                                is Lambda -> {
                                    // FIXME: do nothing for now
                                }

                                is Symbol -> {
                                    // FIXME: do nothing for now
                                }

                                // An operator passed as data — `(cons-atom + (1 2))` in a body:
                                // the symbol has no type to infer here.
                                is Special -> {}

                                else -> TODO("it=$arg")
                            }
                        }
                    expression.type = resolvedSymbol.arrowType().types.last()
                } else {
                    if (symbols.definedFunctions[functionName] == null) {
                        messageCollector.add(CannotResolveSymbolMessage(functionName, expression.position))
                        throw UndefinedSymbolException(functionName)
                    }
                }
            }

            is Special -> when (atom.value) {
                Predefined.IF -> {
                    val (_, cond, thenBranch, elseBranch) = expression.atoms
                    inferType(cond, scope)
                    inferType(thenBranch, scope)
                    inferType(elseBranch, scope, thenBranch.type)
                    inferType(thenBranch, scope, elseBranch.type)
                    // TODO: check types of then and else
                    // TODO: for simplicity now (should be unified)
                    expression.type = thenBranch.type ?: elseBranch.type
                }

                Predefined.COND_EQ,
                Predefined.COND_NEQ,
                Predefined.COND_LT,
                Predefined.COND_GT,
                Predefined.COND_LE,
                Predefined.COND_GE -> {
                    val (_, lhs, rhs) = expression.atoms
                    inferType(lhs, scope)
                    inferType(rhs, scope)
                    // A clause's PATTERN test, matched structurally (`(== $var0 (S $x))`, see
                    // OperatorEmitter): the parameter is a term whatever another clause's literal
                    // (`(f 0)`) or the pattern's head (`(g $x)`, a function of Int) would make it,
                    // so it is an Atom and nothing propagates.
                    if (isClausePatternTest(expression)) {
                        typeAsTerm(lhs as Variable, scope)
                    } else {
                        // Propagate a known side's type to an unknown side: `(== $v 5)` infers
                        // `$v: Int`.
                        if (lhs.type != null && rhs.type == null) {
                            rhs.type = lhs.type
                            if (rhs is Variable) scope.data[rhs.name] = lhs.type!!
                        }
                        if (lhs.type == null && rhs.type != null) {
                            lhs.type = rhs.type
                            if (lhs is Variable) scope.data[lhs.name] = rhs.type!!
                        }
                    }
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.TIMES, Predefined.MINUS, Predefined.PLUS,
                Predefined.DIVIDE, Predefined.DIV, Predefined.MOD -> {
                    val operands = expression.arguments()
                    operands.forEach { inferType(it, scope) }
                    inferArithmeticOperandTypes(atom.value, operands, scope)
                }

                Predefined.RUN_SEQ, Predefined.SEQ -> {
                    expression.arguments().forEach { inferType(it, scope) }
                    expression.type = expression.atoms.lastOrNull()?.type ?: GroundedType.ATOM
                }

                Predefined.MAP_, Predefined.FLAT_MAP_ -> { /* skip it */
                }

                Predefined.AND, Predefined.OR, Predefined.XOR, Predefined.NOT -> {
                    expression.arguments().forEach {
                        inferType(it, scope)
                    }
                    expression.type = GroundedType.BOOLEAN
                }

                Predefined.QUOTE -> {
                    expression.type = GroundedType.ATOM
                }

                // `(= …)`, `(: …)`, `(@ …)`, `(-> …)` in a rule body are terms: `(= (mk $x) (= (q $x) done))`
                // answers the rule `(= (q 1) done)` for `(mk 1)`. Codegen dispatches a binary `=`
                // (a reflective rule may rewrite it) and quotes the others.
                Predefined.PATTERN, Predefined.TYPE, Predefined.ANNOTATION, Predefined.ARROW -> {
                    expression.arguments().forEach { inferType(it, scope) }
                    expression.type = GroundedType.ATOM
                }

                else -> TODO("atom=$atom")
            }

            is Lambda -> {
                // Inline lambda application `((\ params body) args)`, e.g. a desugared `let`.
                expression.atoms.drop(1).forEach { inferType(it, scope) }
                expression.type = atom.returnType ?: GroundedType.ATOM
            }

            is Expression -> {
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Grounded<*> -> {
                // A literal-headed expression — `(1 2 $d)` — is a data tuple, typed ATOM; its
                // elements still need types for nested calls.
                expression.atoms.forEach { inferType(it, scope) }
                expression.type = GroundedType.ATOM
            }

            is Variable -> {
                // Variable-headed application `($f x y)`: typed by the variable's ArrowType if
                // any, otherwise ATOM; dispatched at run time by `JettaCallSite`.
                expression.atoms.drop(1).forEach { inferType(it, scope) }
                val arrow = atom.type as? ArrowType
                expression.type = arrow?.types?.lastOrNull() ?: GroundedType.ATOM
            }

            else -> TODO("atom=$atom")
        }
    }

    private fun ResolvedSymbol.paramTypes(): List<Atom> = arrowType().types.dropLast(1)
}

/**
 * Whether a clause cond's `(== lhs rhs)` tests a parameter against a PATTERN — a right side with a
 * variable in it that is not a `quote`, matched structurally (`(== $var0 (S $x))`, see
 * `OperatorEmitter`). Only asked of clause conds: in a body the same shape compares values.
 */
internal fun comparesToPattern(lhs: Atom, rhs: Atom): Boolean =
    lhs is Variable && rhs is Expression && rhs.hasVariable() && !rhs.atoms.firstOrNull().isQuoteHead()

/** Types [variable] `Atom` in [scope], the representation a structural match reads. */
internal fun typeAsTerm(variable: Variable, scope: Scope) {
    variable.type = GroundedType.ATOM
    scope.data[variable.name] = GroundedType.ATOM
}
