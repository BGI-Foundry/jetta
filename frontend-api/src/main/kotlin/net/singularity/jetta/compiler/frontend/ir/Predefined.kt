package net.singularity.jetta.compiler.frontend.ir

import kotlin.contracts.ExperimentalContracts
import kotlin.contracts.contract

object Predefined {
    const val ANNOTATION = "@"
    const val PATTERN = "="
    const val TYPE = ":"
    const val ARROW = "->"
    const val PLUS = "+"
    const val MINUS = "-"
    const val TIMES = "*"
    const val DIVIDE = "/"
    const val COND_EQ = "=="
    const val COND_NEQ = "!="
    const val COND_GT = ">"
    const val COND_GE = ">="
    const val COND_LT = "<"
    const val COND_LE = "<="
    const val IF = "if"
    const val TRUE = "true"
    const val FALSE = "false"
    const val AND = "and"
    const val OR = "or"
    const val NOT = "not"
    const val XOR = "xor"
    const val RUN_SEQ = "run-seq!"
    const val LAMBDA = "\\"
    const val DIV = "div"
    const val MOD = "mod"
    const val MAP_ = "map?"
    const val FLAT_MAP_ = "flat-map?"
    const val SEQ = "seq"
    const val PACKAGE = "package"
    const val QUOTE = "quote"
    const val SELF = "&self"
    /** The value of a term a meta-typed parameter holds unevaluated — `FunctionRewriter.holdMetaParams`. */
    const val FORCE = "__force"
    /** A call to a head whose only rule is added to the space at run time — `FunctionRewriter.dynamicHeads`. */
    const val REDUCE = "__reduce"
    /** Minimal MeTTa's one-step `eval`. */
    const val EVAL = "eval"
    /** `eval` of a rule-defined application, taken as ONE rewrite — `FunctionRewriter.steppedEvalHeads`. */
    const val EVAL_STEP = "__eval-step"
    /** `superpose` over an EVALUATED argument — the union `FunctionRewriter.unionSuperpose` builds. */
    const val SUPERPOSE_VALUE = "__superpose"

    /** The grounded arithmetic operators, whose result is a number. */
    val ARITHMETIC_OPS = setOf(PLUS, MINUS, TIMES, DIVIDE, DIV, MOD)

    /**
     * Non-determinism barriers: grounded functions that consume the whole bag of each argument
     * (`assertEqual` compares bags as multisets). A multivalued call in their argument position is
     * passed as a List rather than lifted into a map/flat-map.
     */
    val BARRIER_FUNCTIONS = setOf("collapse", "collapse-bind", "assertEqual", "assertEqualToResult", "msort", "once", "unique")
}

/** The name of an operator head, whether it is stored as a [Special] or a [Symbol]. */
fun Atom?.operatorName(): String? = when (this) {
    is Special -> value
    is Symbol -> name
    else -> null
}

object PredefinedAtoms {
    val MAP_ = Special(Predefined.MAP_)
    val FLAT_MAP_ = Special(Predefined.FLAT_MAP_)
    val MULTIVALUED = Symbol("multivalued")
    val EXPORT = Symbol("export")

    /**
     * Marks a `=` rule whose name JeTTa grounds natively: resolution prefers the builtin, so the
     * definition is unreachable as a CALL and codegen emits no method for it. The rule itself is
     * still a space atom, so the reflective path is unaffected.
     */
    val SHADOWED_BY_RUNTIME = Symbol("shadowed-by-runtime")
    val QUOTE = Special(Predefined.QUOTE)
}

/** The compiler's internal quote head, a [Special]: a source `(quote X)` becomes one of these. */
fun Atom?.isQuoteHead(): Boolean = this == PredefinedAtoms.QUOTE

/** A quote head in either spelling: the internal [Special] or a `quote` [Symbol] still in source form. */
fun Atom?.isAnyQuoteHead(): Boolean = this == PredefinedAtoms.QUOTE || (this as? Symbol)?.name == Predefined.QUOTE

/** `(quote X)` under the internal quote head. */
@OptIn(ExperimentalContracts::class)
fun Atom?.isQuoteForm(): Boolean {
    contract { returns(true) implies (this@isQuoteForm is Expression) }
    return this is Expression && atoms.size == 2 && atoms[0] == PredefinedAtoms.QUOTE
}

/**
 * True when this expression applies a grounded operator to a number of operands it cannot take —
 * usually a partial application passed to a higher-order function, like `(mymap (== 1) …)`.
 *
 * Such a form is DATA. The resolver, `CanonicalFormRewriter` and codegen all destructure operator
 * shapes, so they share this one test. Operators not listed are variadic.
 */
fun Expression.isMisappliedSpecial(): Boolean {
    val op = (atoms.firstOrNull() as? Special)?.value ?: return false
    val operands = atoms.size - 1
    return when (op) {
        Predefined.IF -> operands != 3
        Predefined.NOT -> operands != 1
        Predefined.COND_EQ, Predefined.COND_NEQ,
        Predefined.COND_LT, Predefined.COND_GT, Predefined.COND_LE, Predefined.COND_GE,
        Predefined.DIVIDE, Predefined.DIV, Predefined.MOD,
        Predefined.AND, Predefined.OR, Predefined.XOR -> operands != 2
        // `+`/`-`/`*` fold over their whole operand list, so any arity from two up is in shape;
        // codegen emits the first two and folds the rest. One operand is a partial application.
        Predefined.PLUS, Predefined.MINUS, Predefined.TIMES -> operands < 2
        else -> false
    }
}

fun Atom.isBooleanExpression(): Boolean =
    if (this is Special) {
        when (this.value) {
            Predefined.COND_EQ,
            Predefined.COND_NEQ,
            Predefined.COND_GT,
            Predefined.COND_GE,
            Predefined.COND_LT,
            Predefined.COND_LE,
            Predefined.AND,
            Predefined.OR,
            Predefined.NOT,
            Predefined.XOR -> true

            else -> false
        }
    } else false