package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.ArrowType
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.GroundedType
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.ResolvedSymbol
import net.singularity.jetta.compiler.frontend.ir.SeqType
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.JvmMethod
import net.singularity.jetta.compiler.frontend.resolve.toJvmType

/**
 * A builtin implemented by a static JVM method.
 *
 * [type] is its MeTTa signature; the JVM descriptor follows from it unless given, and the builtin
 * is multivalued when the result is a [SeqType]. [inert] lists the parameters whose argument
 * reaches the method unreduced (see [JvmMethod.inertAtomParams]); [terms], the further ones where the
 * reference takes the term although the argument is still reduced here (see [JvmMethod.termParams]). [impure] marks a builtin with an
 * effect, or one reading state that can change, so that a function calling it is not memoized.
 */
private class Builtin(
    val owner: String,
    val name: String,
    val type: ArrowType?,
    val inert: Set<Int> = emptySet(),
    val terms: Set<Int> = emptySet(),
    val impure: Boolean = false,
    descriptor: String? = null,
) {
    val descriptor: String = descriptor ?: descriptorOf(checkNotNull(type))

    fun toResolvedSymbol() = ResolvedSymbol(
        JvmMethod(owner = owner, name = name, descriptor = descriptor, inertAtomParams = inert, termParams = terms),
        type,
        type?.types?.last() is SeqType,
    )

    private companion object {
        fun descriptorOf(type: ArrowType): String =
            type.types.dropLast(1).joinToString("", "(", ")") { it.toJvmType() } + type.types.last().toJvmType()
    }
}

private val ANY = GroundedType.ANY
private val ATOM = GroundedType.ATOM
private val DOUBLE = GroundedType.DOUBLE
private val ATOMS = SeqType(ATOM)

private fun fn(vararg types: Atom) = ArrowType(*types)

/** A unary function value, as `ifEqual`/`unifyMatch` branches and the `letMatch` body. */
private val THUNK = fn(ATOM, ATOM)

private val EXTERNALS: List<Builtin> = buildList {
    add(Builtin(RuntimeNames.RANDOM, "random", null, impure = true, descriptor = "()D"))
    add(Builtin(RuntimeNames.RANDOM, "seed", null, impure = true, descriptor = "(J)V"))
    add(
        Builtin(
            RuntimeNames.RANDOM, "generate", fn(fn(DOUBLE, DOUBLE), DOUBLE, DOUBLE, DOUBLE, SeqType(DOUBLE)),
            impure = true,
        )
    )
    // The reference name, bang included. Answers the unit atom, not void: the reference stdlib
    // sequences prints as `(let () (println! …) NEXT)`, which needs a value.
    add(Builtin(RuntimeNames.IO, "println!", fn(ANY, ATOM), impure = true))
    // Both answer the unit atom `()`, as `println!` does: a void call could not be a value.
    add(Builtin(RuntimeNames.ASSERTIONS, "assertEqual", fn(ANY, ANY, ATOM), impure = true))
    add(Builtin(RuntimeNames.ASSERTIONS, "assertEqualToResult", fn(ANY, ANY, ATOM), terms = setOf(1), impure = true))
    // The `_assert-results-are-*` family: the grounded comparison every `assertEqual*` in hyperon's
    // `stdlib.metta` is built on (as in the reference's `stdlib/debug.rs`). Both result bags are ANY:
    // they arrive as result `List`s, not Atoms. The assert term is inert: it is the caller's own
    // self-application, passed for the error message, so reducing it would recurse forever. The
    // `-msg` variants' fourth parameter REPLACES the generated report and is inert for the same
    // reason. All answer the unit atom, since the library calls them in the tail of a `chain`.
    for (op in listOf("_assert-results-are-equal", "_assert-results-are-alpha-equal")) {
        add(Builtin(RuntimeNames.ASSERTIONS, op, fn(ANY, ANY, ATOM, ATOM), inert = setOf(2), impure = true))
    }
    for (op in listOf("_assert-results-are-equal-msg", "_assert-results-are-alpha-equal-msg")) {
        add(Builtin(RuntimeNames.ASSERTIONS, op, fn(ANY, ANY, ATOM, ATOM, ATOM), inert = setOf(2, 3), impure = true))
    }
    // The space is ANY in every space-taking builtin: a baked `&name` String or an Atom arriving
    // through a variable, as in the stdlib's `(= (add-reduct $dst $atom) (add-atom $dst $atom))`.
    // The pattern is Atom, not Expression, so `(match &kb $x $x)` is legal.
    add(Builtin(RuntimeNames.SPACES, "match", fn(ANY, ATOM, ATOM, ATOMS), impure = true))
    // `matchReduce`: results go through the grounded-op reducer, for a template that is a
    // grounded-operator expression (`(- $y $x)`). `matchReduceDeep`: through the FULL evaluator,
    // for a template that is a bare variable (for `(= <head> $x)` it is a rule BODY that hyperon
    // evaluates). `matchReduceTemplate`: the template is reduced applicatively, for one whose
    // nested calls are over the match's own pattern variables, which a compiled template lambda
    // would capture before the match binds them.
    for (op in listOf("matchReduce", "matchReduceDeep", "matchReduceTemplate")) {
        add(Builtin(RuntimeNames.SPACES, op, fn(ANY, ATOM, ATOM, ATOMS), impure = true))
    }
    add(Builtin(RuntimeNames.CONVERT, "superpose", fn(ATOM, ATOMS), terms = setOf(0), impure = true))
    // `__superpose`: the same enumeration over an argument that IS evaluated (it is not `superpose`
    // for the resolver's data rule); emitted only by `FunctionRewriter.unionSuperpose`.
    add(Builtin(RuntimeNames.CONVERT, Predefined.SUPERPOSE_VALUE, fn(ATOM, ATOMS)))
    // `empty`: the empty result bag; prunes a branch.
    add(Builtin(RuntimeNames.CONVERT, "empty", fn(ATOMS)))
    // `unique`: non-determinism barrier, answers the distinct results of the whole bag.
    add(Builtin(RuntimeNames.CONVERT, "unique", fn(ANY, ATOMS)))
    // `__unquote`: strip one `quote` layer; LetRewriter lowers `(let (quote $v) VAL BODY)` to
    // `(let $v (__unquote VAL) BODY)`. Internal name: the user-level `unquote` is the library's
    // `(= (unquote (quote $atom)) $atom)`.
    add(Builtin(RuntimeNames.CONVERT, "__unquote", fn(ANY, ATOM)))
    // Space mutation. The atom is stored as written (the reference declares it `Atom`): an added
    // rule must not have its body evaluated. `add-reduct` is the library's reducing variant.
    add(Builtin(RuntimeNames.SPACES, "add-atom", fn(ANY, ATOM, ATOM), inert = setOf(1), impure = true))
    add(Builtin(RuntimeNames.SPACES, "remove-atom", fn(ANY, ATOM, ATOM), inert = setOf(1), impure = true))
    add(Builtin(RuntimeNames.SPACES, "get-atoms", fn(ANY, ATOMS), impure = true))
    // `import!`: runtime, order-sensitive module import. The module is ATOM so the bare module
    // Symbol is not reduced.
    add(Builtin(RuntimeNames.SPACES, "import!", fn(ANY, ATOM, ATOM), terms = setOf(1), impure = true))
    // `is-var`: the argument is ATOM so a variable arrives as a Variable, not as its binding.
    add(Builtin(RuntimeNames.ATOM_OPS, "is-var", fn(ATOM, ATOM)))
    // `decons-atom` / `cons-atom`: the split/prepend pair the reference stdlib builds its list
    // operations on. `decons-atom` yields the two-element `(head (tail…))` shape, which makes the
    // two exact inverses.
    add(Builtin(RuntimeNames.ATOM_OPS, "decons-atom", fn(ATOM, ATOM), terms = setOf(0)))
    add(Builtin(RuntimeNames.ATOM_OPS, "cons-atom", fn(ATOM, ATOM, ATOM), terms = setOf(0, 1)))
    // The reference stdlib's `*-math` family plus `min-atom`/`max-atom`. Parameters are ATOM rather
    // than DOUBLE: answers are not type-uniform (`(abs-math -5)` is `5`, `(sqrt-math 9)` is `3.0`),
    // and a non-numeric operand must reach the method to answer `(Error … (BadArgType 1 Number String))`.
    for (op in listOf(
        "sqrt-math", "abs-math", "trunc-math", "ceil-math", "floor-math", "round-math",
        "sin-math", "asin-math", "cos-math", "acos-math", "tan-math", "atan-math",
        "isnan-math", "isinf-math", "min-atom", "max-atom",
    )) {
        add(Builtin(RuntimeNames.MATH_OPS, op, fn(ATOM, ATOM)))
    }
    for (op in listOf("pow-math", "log-math")) {
        add(Builtin(RuntimeNames.MATH_OPS, op, fn(ATOM, ATOM, ATOM)))
    }
    // Multiset operations over expressions. ATOM parameters: an operand like `(a b c d d)` is data
    // and must arrive unevaluated.
    add(Builtin(RuntimeNames.ATOM_SET_OPS, "unique-atom", fn(ATOM, ATOM), terms = setOf(0)))
    for (op in listOf("union-atom", "intersection-atom", "subtraction-atom")) {
        add(Builtin(RuntimeNames.ATOM_SET_OPS, op, fn(ATOM, ATOM, ATOM), terms = setOf(0, 1)))
    }
    add(Builtin(RuntimeNames.ATOM_OPS, "car-atom", fn(ATOM, ATOM), terms = setOf(0)))
    add(Builtin(RuntimeNames.ATOM_OPS, "size-atom", fn(ATOM, ATOM), terms = setOf(0)))
    add(Builtin(RuntimeNames.ATOM_OPS, "cdr-atom", fn(ATOM, ATOM), terms = setOf(0)))
    // `get-type`: the type(s) of its argument, or empty when ill-typed. Reads the `:` facts.
    // Fully inert: `(drop (Cons 1 Nil))` is type-checked as written, not evaluated.
    add(Builtin(RuntimeNames.TYPE_CHECKS, "get-type", fn(ATOM, ATOMS), inert = setOf(0), impure = true))
    // `for-each-in-atom`: apply a function to each element for its effect, answer `()`. Both inert:
    // the first is a data tuple, and the second is the NAME of a function, which must not be
    // reduced at the call site.
    add(Builtin(RuntimeNames.ATOM_OPS, "for-each-in-atom", fn(ATOM, ATOM, ATOM), inert = setOf(0, 1), impure = true))
    // `=alpha`: alpha-equivalence. Both inert: their variables are part of the comparison.
    add(Builtin(RuntimeNames.ATOM_OPS, "=alpha", fn(ATOM, ATOM, ATOM), inert = setOf(0, 1)))
    add(Builtin(RuntimeNames.TYPE_CHECKS, "get-type-space", fn(ANY, ATOM, ATOMS), inert = setOf(1), impure = true))
    // `get-doc` reads the `@doc`/`:` facts in `&self` and answers a `@doc-formal` structure (or
    // `Empty`); `help!` prints it.
    add(Builtin(RuntimeNames.DOCS, "get-doc", fn(ATOM, ATOM), terms = setOf(0), impure = true))
    add(Builtin(RuntimeNames.DOCS, "help!", fn(ATOM, ATOM), terms = setOf(0), impure = true))
    // `set-watermark!`: the per-run prologue emitted by FunctionRewriter.mkMain. Sets
    // JettaProgram.currentWatermark, so a run's type and doc queries see only facts declared above it.
    add(Builtin(RuntimeNames.JETTA_PROGRAM, "set-watermark!", fn(ATOM, ATOM), impure = true))
    // `pragma!`: the reference's runtime mode flags. Both inert: `auto` / `bare-minimal` are bare
    // symbols, and a numeric value must arrive as the literal. See Pragmas for which settings act.
    add(Builtin(RuntimeNames.PRAGMAS, "pragma!", fn(ATOM, ATOM, ATOM), inert = setOf(0, 1), impure = true))
    // `nop`: reduce the argument for its effect, answer `()`. The library defines `nop` at two
    // arities, and one name compiles to one function shaped by its first (nullary) clause, so this
    // builtin serves `(nop x)`. It can go once a name may carry clauses of several arities.
    add(Builtin(RuntimeNames.EVALUATION, "nop", fn(ANY, ATOM), impure = true))
    // Mutable state: `new-state` creates a cell, `bind!` names it via a token, `get-state` reads,
    // `change-state!` writes. Cells and tokens are ATOM (data, unreduced). `bind!`'s value is ANY
    // so `(bind! s (new-state x))` reduces the `new-state` first; so is `change-state!`'s, since
    // hyperon's signature `(-> (StateMonad $t) $t (StateMonad $t))` takes a value, not a meta-Atom.
    add(Builtin(RuntimeNames.STATES, "new-state", fn(ATOM, ATOM), impure = true))
    add(Builtin(RuntimeNames.STATES, "bind!", fn(ATOM, ANY, ATOM), impure = true))
    add(Builtin(RuntimeNames.STATES, "get-state", fn(ATOM, ATOM), impure = true))
    add(Builtin(RuntimeNames.STATES, "change-state!", fn(ATOM, ANY, ATOM), impure = true))
    add(Builtin(RuntimeNames.CONVERT, "collapse", fn(ANY, ATOM), impure = true))
    // `collapse-bind` / `superpose-bind`: minimal MeTTa's collapse and its inverse, over
    // `(atom bindings)` pairs. `collapse-bind` is a barrier (Predefined.BARRIER_FUNCTIONS).
    add(Builtin(RuntimeNames.CONVERT, "collapse-bind", fn(ANY, ATOM), impure = true))
    add(Builtin(RuntimeNames.CONVERT, "superpose-bind", fn(ATOM, ATOMS), impure = true))
    // `msort`: sort a tuple (typically a `collapse` result) into a canonical order, so a
    // non-deterministic bag can be compared against a literal.
    add(Builtin(RuntimeNames.CONVERT, "msort", fn(ANY, ATOM)))
    // `once`: non-determinism barrier keeping the first result (see Predefined.BARRIER_FUNCTIONS).
    add(Builtin(RuntimeNames.CONVERT, "once", fn(ANY, ATOM)))
    // `eval`: JettaJit compiles, loads and invokes the data term at call time. The argument is
    // ANY: it may arrive as an already evaluated result bag, the reference stdlib's shape throughout
    // (`(eval (get-metatype …))`), which `JettaJit.eval` passes through. `evalc` / `metta` are the
    // space-scoped and full-interpreter flavours; their extra arguments (the space, and for `metta`
    // the expected type) are accepted for reference compatibility.
    add(Builtin(RuntimeNames.JETTA_JIT, "eval", fn(ANY, ATOMS), impure = true))
    // `__eval-step`: `eval` of a rule-defined application as ONE rewrite (JettaJit.`__eval-step`).
    // The application is inert — passed as written, its arguments unevaluated and unchecked: the
    // reference's `eval` does not type-check (`(eval (num a))` with a Number param answers `a`).
    add(Builtin(RuntimeNames.JETTA_JIT, Predefined.EVAL_STEP, fn(ATOM, ATOMS), inert = setOf(0), impure = true))
    add(Builtin(RuntimeNames.JETTA_JIT, "evalc", fn(ANY, ANY, ATOMS), impure = true))
    add(Builtin(RuntimeNames.JETTA_JIT, "metta", fn(ANY, ANY, ANY, ATOMS), impure = true))
    add(
        Builtin(
            RuntimeNames.SPACES, "matchEval", fn(ATOM, ATOM, ATOM, fn(ATOM, ATOMS), ATOMS), impure = true,
            descriptor = "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/Expression;" +
                "Lnet/singularity/jetta/compiler/frontend/ir/Atom;L${RuntimeNames.JETTA_FUNCTION};)Ljava/util/List;",
        )
    )
    // `letMatch`: the runtime of a pattern-`let` (`(let (List $t) VALUE BODY)`), emitted by
    // LetRewriter. The body is a lambda over the pattern's variables. The pattern is inert, or a
    // variable-headed pattern like `($head $tail)` would compile to a var-head dispatch call.
    add(Builtin(RuntimeNames.EVALUATION, "letMatch", fn(ATOM, ANY, THUNK, ATOMS), inert = setOf(0), impure = true))
    // `__force`: the value of a term a meta-typed parameter was handed unevaluated; emitted only by
    // `FunctionRewriter.forceHeldParams`. Inert: the held term arrives as it is, and this evaluates
    // it. Multivalued: each use answers ALL its results, so `(+ $x $x)` over `(superpose (1 2))`
    // is 2 3 3 4 in the reference.
    add(Builtin(RuntimeNames.EVALUATION, Predefined.FORCE, fn(ATOM, ATOMS), inert = setOf(0), impure = true))
    // `__reduce`: a call to a head whose only rules are added to the space at run time; emitted
    // only by `FunctionRewriter`. The argument is the call as data, its arguments evaluated.
    add(Builtin(RuntimeNames.EVALUATION, Predefined.REDUCE, fn(ATOM, ATOMS), impure = true))
    // `sealed`: rename every variable in the second argument except those listed in the first.
    // `atom-subst`: plain substitution, native because the reference definition relies on `chain`
    // binding the variable a value names, which the `chain`→`let` lowering cannot express. Both
    // operate on the terms as written, so every argument is inert.
    add(Builtin(RuntimeNames.ATOM_OPS, "sealed", fn(ATOM, ATOM, ATOM), inert = setOf(0, 1)))
    add(Builtin(RuntimeNames.ATOM_OPS, "atom-subst", fn(ATOM, ATOM, ATOM, ATOM), inert = setOf(0, 1, 2)))
    // `context-space`: the space the current evaluation happens in, which the reference stdlib
    // threads into `metta` / `get-type-space` / `add-atom`. Answers a Symbol naming the space.
    add(Builtin(RuntimeNames.SPACES, "context-space", fn(ATOM), impure = true))
    // `_minimal-foldl-atom`: the grounded fold under the reference `foldl-atom`. All inert: two
    // arguments are variables naming the slots of the operation template, so `(+ $a $b)` must
    // arrive as data. Multivalued: a step with several results forks the fold.
    add(
        Builtin(
            RuntimeNames.ATOM_OPS, "_minimal-foldl-atom", fn(ATOM, ATOM, ATOM, ATOM, ATOM, ATOM, ATOMS),
            inert = setOf(0, 1, 2, 3, 4, 5), impure = true,
        )
    )
    // `get-metatype`: Symbol / Variable / Expression / Grounded. Inert, so `(get-metatype (+ 1 2))`
    // is `Expression`, not the metatype of `3`.
    add(Builtin(RuntimeNames.ATOM_OPS, "get-metatype", fn(ATOM, ATOM), inert = setOf(0)))
    // `ifEqual` / `unifyMatch`: the runtimes of minimal MeTTa's `(if-equal $a $b $then $else)` and
    // `(unify $a $b $then $else)`, emitted by FunctionRewriter. The atoms are inert (hyperon
    // declares `unify` as `(-> Atom Atom Atom Atom %Undefined%)`; `ifEqual` compares them
    // structurally), and the branches are lambdas so the untaken one, often an `(Error …)`, is not
    // evaluated. `unifyMatch`'s first argument names the then-branch's parameters.
    add(Builtin(RuntimeNames.EVALUATION, "ifEqual", fn(ATOM, ATOM, THUNK, THUNK, ATOMS), inert = setOf(0, 1), impure = true))
    add(Builtin(RuntimeNames.EVALUATION, "unifyMatch", fn(ATOM, ATOM, ATOM, THUNK, THUNK, ATOMS), inert = setOf(0, 1, 2), impure = true))
}

/** Names a function must not call to be memoized; see [Builtin.impure]. */
internal val IMPURE_EXTERNALS: Set<String> = EXTERNALS.filter { it.impure }.mapTo(HashSet()) { it.name }

fun registerExternals(context: Context) {
    EXTERNALS.forEach { context.addSystemFunction(it.toResolvedSymbol()) }
}
