package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.ArrowType
import net.singularity.jetta.compiler.frontend.ir.GroundedType
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.ResolvedSymbol
import net.singularity.jetta.compiler.frontend.ir.SeqType
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.JvmMethod

fun registerExternals(context: Context) {
    val random = JvmMethod(
        owner = RuntimeNames.RANDOM,
        name = "random",
        descriptor = "()D"
    )
    val seed = JvmMethod(
        owner = RuntimeNames.RANDOM,
        name = "seed",
        descriptor = "(J)V"
    )
    context.addSystemFunction(ResolvedSymbol(random, null, false))
    context.addSystemFunction(ResolvedSymbol(seed, null, false))
    val generate = JvmMethod(
        owner = RuntimeNames.RANDOM,
        name = "generate",
        descriptor = "(L${RuntimeNames.JETTA_FUNCTION};DDD)Ljava/util/List;",
    )
    context.addSystemFunction(ResolvedSymbol(generate,
        ArrowType(ArrowType(GroundedType.DOUBLE, GroundedType.DOUBLE),
            GroundedType.DOUBLE, GroundedType.DOUBLE,
            GroundedType.DOUBLE, SeqType(GroundedType.DOUBLE)
        ), true))
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = RuntimeNames.IO,
                // The reference name, bang included: hyperon has `println!`, not `println`.
                name = "println!",
                // Returns the unit expression `()`, not void: the reference stdlib sequences prints
                // as `(let () (println! …) NEXT)`, which needs a value.
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ), ArrowType(GroundedType.ANY, GroundedType.ATOM), false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = RuntimeNames.ASSERTIONS,
                name = "assertEqual",
                descriptor = "(Ljava/lang/Object;Ljava/lang/Object;)V"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ANY, GroundedType.UNIT),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = RuntimeNames.ASSERTIONS,
                name = "assertEqualToResult",
                descriptor = "(Ljava/lang/Object;Ljava/lang/Object;)V"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ANY, GroundedType.UNIT),
            false
        )
    )
    // The `_assert-results-are-*` family: the grounded comparison every `assertEqual*` in
    // hyperon's `stdlib.metta` is built on (registered as in the reference's `stdlib/debug.rs`).
    // Both result bags are ANY: they arrive as result `List`s, not Atoms. The assert term is
    // inert: it is the caller's own self-application, passed for the error message, so
    // reducing it would re-enter the assert and recurse forever.
    listOf("_assert-results-are-equal", "_assert-results-are-alpha-equal").forEach { op ->
        context.addSystemFunction(
            ResolvedSymbol(
                JvmMethod(
                    owner = RuntimeNames.ASSERTIONS,
                    name = op,
                    descriptor = "(Ljava/lang/Object;Ljava/lang/Object;" +
                            "Lnet/singularity/jetta/compiler/frontend/ir/Atom;)" +
                            "Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                    inertAtomParams = setOf(2),
                ),
                // Answers the unit atom `()`, not void: the library calls this in the tail of a
                // `chain`, which is a value position.
                ArrowType(GroundedType.ANY, GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM),
                false
            )
        )
    }
    // The `-msg` pair, whose fourth parameter REPLACES the generated report. Inert for the same
    // reason as the assert term: it is the message the caller wrote, not something to evaluate.
    listOf("_assert-results-are-equal-msg", "_assert-results-are-alpha-equal-msg").forEach { op ->
        context.addSystemFunction(
            ResolvedSymbol(
                JvmMethod(
                    owner = RuntimeNames.ASSERTIONS,
                    name = op,
                    descriptor = "(Ljava/lang/Object;Ljava/lang/Object;" +
                            "Lnet/singularity/jetta/compiler/frontend/ir/Atom;" +
                            "Lnet/singularity/jetta/compiler/frontend/ir/Atom;)" +
                            "Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                    inertAtomParams = setOf(2, 3),
                ),
                ArrowType(
                    GroundedType.ANY, GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM,
                    GroundedType.ATOM,
                ),
                false
            )
        )
    }
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "match",
                // Space is Object: a baked `&name` String or an Atom arriving through a variable.
                // Pattern is Atom, not Expression, so `(match &kb $x $x)` is legal.
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `matchReduce` — `match` whose results go through the grounded-op reducer. Used for a
    // template that is a grounded-operator expression (`(- $y $x)`), so it is evaluated.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "matchReduce",
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `matchReduceDeep` — as above, but each result goes through the FULL evaluator. The
    // rewriter routes a `match` whose TEMPLATE is a bare VARIABLE here: the value bound to it
    // is arbitrary, and for the `(= <head> $x)` query it is a rule BODY that hyperon evaluates.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "matchReduceDeep",
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `matchReduceTemplate` — as above, but the template is reduced applicatively. Used for a
    // template whose nested calls are over the match's own pattern variables: a compiled
    // template lambda would capture them before the match binds them.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "matchReduceTemplate",
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "superpose",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `__superpose` — the same enumeration over an argument that IS evaluated (it is not
    // `superpose` for the resolver's data rule); emitted only by `FunctionRewriter.unionSuperpose`.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = Predefined.SUPERPOSE_VALUE,
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `empty` — the empty result bag; prunes a branch.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "empty",
                descriptor = "()Ljava/util/List;"
            ),
            ArrowType(SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `unique` — non-determinism barrier: consumes the whole bag, returns the distinct results.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "unique",
                descriptor = "(Ljava/lang/Object;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `__unquote` — strip one `quote` layer; LetRewriter lowers `(let (quote $v) VAL BODY)` to
    // `(let $v (__unquote VAL) BODY)`. ANY, so the argument is reduced before stripping.
    // Internal name: the user-level `unquote` is the library's `(= (unquote (quote $atom)) $atom)`.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "__unquote",
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    // Space mutation built-ins. The atom arg is not reduced: `add-atom` stores data verbatim
    // (hyperon's `add-reduct` is the reducing variant). `add-atom`/`remove-atom` return the
    // unit atom `()`, as in hyperon; `get-atoms` returns the space's atom bag.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "add-atom",
                // The space is Object, like `match`'s: it may arrive as a variable's value, as in
                // the stdlib's `(= (add-reduct $dst $atom) (add-atom $dst $atom))`.
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                // Stored as written (the reference declares it `Atom`): an added rule must not
                // have its body evaluated.
                inertAtomParams = setOf(1)
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "remove-atom",
                // Object space and an inert atom — see `add-atom` above.
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                inertAtomParams = setOf(1)
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-atoms",
                // Object space — see `add-atom` above.
                descriptor = "(Ljava/lang/Object;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `import!` — runtime, order-sensitive module import (hyperon semantics). The module arg is
    // ATOM so the bare module Symbol is not reduced. Returns the unit atom `()`.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "import!",
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `is-var` — variable predicate. Argument is ATOM (unreduced) so a variable reaches the
    // builtin as a Variable, not as its binding.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "is-var",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `decons-atom` / `cons-atom` — the split/prepend pair the reference stdlib builds its list
    // operations on (`car-atom`, `cdr-atom`, `foldl-atom`, … are all defined in MeTTa in terms of
    // `decons-atom`). `decons-atom` yields the TWO-element `(head (tail…))` shape, not the flat
    // expression, which is what makes the two exact inverses.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "decons-atom",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "cons-atom",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // The reference stdlib's `*-math` family plus `min-atom`/`max-atom` (runtime MathOps).
    // Parameters are ATOM rather than DOUBLE: answers are not type-uniform (`(abs-math -5)` is
    // `5`, `(sqrt-math 9)` is `3.0`), and a non-numeric operand must reach the method so it can
    // answer the reference's `(Error … (BadArgType 1 Number String))`.
    val ATOM_D = "Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
    listOf(
        "sqrt-math", "abs-math", "trunc-math", "ceil-math", "floor-math", "round-math",
        "sin-math", "asin-math", "cos-math", "acos-math", "tan-math", "atan-math",
        "isnan-math", "isinf-math", "min-atom", "max-atom",
    ).forEach { op ->
        context.addSystemFunction(
            ResolvedSymbol(
                JvmMethod(
                    owner = "net/singularity/jetta/runtime/MathOps",
                    name = op,
                    descriptor = "($ATOM_D)$ATOM_D",
                ),
                ArrowType(GroundedType.ATOM, GroundedType.ATOM),
                false
            )
        )
    }
    listOf("pow-math", "log-math").forEach { op ->
        context.addSystemFunction(
            ResolvedSymbol(
                JvmMethod(
                    owner = "net/singularity/jetta/runtime/MathOps",
                    name = op,
                    descriptor = "($ATOM_D$ATOM_D)$ATOM_D",
                ),
                ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
                false
            )
        )
    }
    // Multiset operations over expressions (runtime AtomSetOps). ATOM parameters: an operand
    // like `(a b c d d)` is data and must arrive un-evaluated.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/AtomSetOps",
                name = "unique-atom",
                descriptor = "($ATOM_D)$ATOM_D",
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    listOf("union-atom", "intersection-atom", "subtraction-atom").forEach { op ->
        context.addSystemFunction(
            ResolvedSymbol(
                JvmMethod(
                    owner = "net/singularity/jetta/runtime/AtomSetOps",
                    name = op,
                    descriptor = "($ATOM_D$ATOM_D)$ATOM_D",
                ),
                ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
                false
            )
        )
    }
    // `car-atom` / `cdr-atom` — head and tail of an expression (`(car-atom (a b c))` → `a`,
    // `(cdr-atom (a b c))` → `(b c)`).
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "car-atom",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "cdr-atom",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `get-type` — infer the MeTTa type of its argument. Returns a bag: the type(s), or empty
    // when ill-typed. Impure (reads the `:` facts), so listed in Emitter.impureGrounded.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-type",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;",
                // Fully inert: `(drop (Cons 1 Nil))` is type-checked as written, not evaluated.
                inertAtomParams = setOf(0)
            ),
            ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `for-each-in-atom` — apply a function to each element for its effect, answer `()`.
    // Both parameters are INERT: the first is a data tuple whose head means nothing as an
    // application, and the second is the NAME of a function, which must not be reduced at the
    // call site (`println!` with no argument is not what is meant).
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "for-each-in-atom",
                descriptor = "($ATOM_D$ATOM_D)$ATOM_D",
                inertAtomParams = setOf(0, 1)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `=alpha` — alpha-equivalence. Both operands are INERT: they are terms to compare, and
    // their variables are part of the comparison rather than something to bind or reduce.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "=alpha",
                descriptor = "($ATOM_D$ATOM_D)$ATOM_D",
                inertAtomParams = setOf(0, 1)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `get-type-space` — `get-type` against a given space; the atom is inert, as for `get-type`.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-type-space",
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;",
                inertAtomParams = setOf(1)
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `get-doc` / `help!` — documentation. The argument is unreduced; get-doc reads the
    // `@doc`/`:` facts in `&self` and returns a `@doc-formal` structure (or `Empty`), help!
    // prints it. Both impure.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-doc",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "help!",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `set-watermark!` — compiler-internal per-run prologue emitted by FunctionRewriter.mkMain.
    // Takes a fact count and sets JettaProgram.currentWatermark, so a run's type and doc queries
    // see only facts declared above it. Impure, so listed in Emitter.impureGrounded.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "set-watermark!",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `pragma!` — the reference's runtime mode flags. BOTH parameters are inert: `auto` /
    // `bare-minimal` are bare symbols that mean nothing as applications, and a numeric value must
    // arrive as the literal. Answers the unit atom, as the reference does. Impure, so listed in
    // Emitter.impureGrounded. See Pragmas for which settings are acted on.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = RuntimeNames.PRAGMAS,
                name = "pragma!",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;" +
                    "Lnet/singularity/jetta/compiler/frontend/ir/Atom;)" +
                    "Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                inertAtomParams = setOf(0, 1),
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `nop` — reduce the argument for its effect, yield `()`.
    // Not a duplicate of the library's `nop`: the library defines it at two arities, and one name
    // compiles to one function shaped by its first (nullary) clause, so this builtin serves
    // `(nop x)`. It can go once a name may carry clauses of several arities.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "nop",
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    // Mutable state: new-state creates a cell, bind! names it via a token, get-state reads,
    // change-state! writes. Value/token args are ATOM (stored/looked-up as data, unreduced);
    // bind!'s value arg is ANY so `(bind! s (new-state x))` reduces the new-state first.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "new-state",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "bind!",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-state",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "change-state!",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            // The new value is ANY, so it is reduced before being stored: hyperon's signature is
            // `(-> (StateMonad $t) $t (StateMonad $t))`, a value, not a meta-Atom.
            ArrowType(GroundedType.ATOM, GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "collapse",
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    // msort — sort a tuple (typically a `collapse` result) into a canonical order so a
    // non-deterministic bag can be compared against a literal.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "msort",
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    // once — non-determinism barrier keeping only the first result (see CanonicalFormRewriter
    // / MarkMultivaluedFunctionsRewriter BARRIER_FUNCTIONS, which route the full bag here).
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/Convert",
                name = "once",
                descriptor = "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM),
            false
        )
    )
    // eval — the JIT-eval primitive: JettaJit compiles, loads and invokes the data term at call
    // time and returns the result bag.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/functions/JettaJit",
                name = "eval",
                // Object, not Atom: the argument may arrive as an already-evaluated result BAG,
                // which is the reference stdlib's shape throughout (`(eval (get-metatype …))`).
                // `JettaJit.eval` passes such a bag through and compiles only genuine data.
                descriptor = "(Ljava/lang/Object;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `evalc` / `metta` — the space-scoped and full-interpreter flavours of `eval`. Same
    // Object-typed code argument and same result bag; the extra arguments (space, and for
    // `metta` the expected type) are accepted for reference compatibility. See JettaJit.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/functions/JettaJit",
                name = "evalc",
                descriptor = "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ANY, SeqType(GroundedType.ATOM)),
            true
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/functions/JettaJit",
                name = "metta",
                descriptor = "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ANY, GroundedType.ANY, SeqType(GroundedType.ATOM)),
            true
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "matchEval",
                descriptor = "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/Expression;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/runtime/functions/JettaFunction;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM, ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)), SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `letMatch` — the runtime of a pattern-`let` (`(let (List $t) VALUE BODY)`), emitted by
    // LetRewriter. The value is evaluated; the body is a lambda over the pattern's variables.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "letMatch",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Ljava/lang/Object;Lnet/singularity/jetta/runtime/functions/JettaFunction;)Ljava/util/List;",
                // The pattern is data and must reach the matcher as written: otherwise a
                // variable-headed pattern like `($head $tail)` compiles to a var-head dispatch call.
                inertAtomParams = setOf(0)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ANY, ArrowType(GroundedType.ATOM, GroundedType.ATOM), SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `__force` — the value of a term a meta-typed parameter was handed unevaluated; emitted only
    // by `FunctionRewriter.holdMetaParams`, never written by a user. The argument is the held
    // parameter itself, so inert: the term must arrive as it is, and this call evaluates it.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = Predefined.FORCE,
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;",
                inertAtomParams = setOf(0)
            ),
            // Multivalued: a held term answers ALL its results, each use independently —
            // `(+ $x $x)` over `(superpose (1 2))` is 2 3 3 4 in the reference.
            ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `__reduce` — a call to a head whose only rules are added to the space at run time; emitted
    // only by `FunctionRewriter`. The argument is the call as data, its arguments evaluated.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = Predefined.REDUCE,
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `sealed` — rename every variable in the second argument except those listed in the first,
    // giving a template locally scoped variables. Both arguments INERT: the operation is on the
    // terms as written. `atom-subst` — plain substitution; native because the reference definition
    // relies on `chain` binding the variable a value names, which the `chain`→`let` lowering
    // cannot express.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "sealed",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                inertAtomParams = setOf(0, 1)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "atom-subst",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                inertAtomParams = setOf(0, 1, 2)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `context-space` — the space the current evaluation happens in, which the reference stdlib
    // threads explicitly into `metta` / `get-type-space` / `add-atom`. Answers a Symbol naming
    // the space, which every space-taking builtin accepts.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "context-space",
                descriptor = "()Lnet/singularity/jetta/compiler/frontend/ir/Atom;"
            ),
            ArrowType(GroundedType.ATOM),
            false
        )
    )
    // `_minimal-foldl-atom` — the grounded fold the reference `foldl-atom` stands on (and through
    // it `add-atoms` / `add-reducts`). All arguments are inert: two are variables naming the slots
    // of the operation template, so `(+ $a $b)` must arrive as data. Multivalued: a step with
    // several results forks the fold.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "_minimal-foldl-atom",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;",
                inertAtomParams = setOf(0, 1, 2, 3, 4, 5)
            ),
            ArrowType(
                GroundedType.ATOM,
                GroundedType.ATOM,
                GroundedType.ATOM,
                GroundedType.ATOM,
                GroundedType.ATOM,
                GroundedType.ATOM,
                SeqType(GroundedType.ATOM),
            ),
            true
        )
    )
    // `get-metatype` — which of MeTTa's four kinds of atom the argument is (Symbol / Variable /
    // Expression / Grounded), as opposed to `get-type`, which reads the `:` declarations. The
    // argument is inert so `(get-metatype (+ 1 2))` is `Expression`, not the metatype of `3`.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-metatype",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                inertAtomParams = setOf(0)
            ),
            ArrowType(GroundedType.ATOM, GroundedType.ATOM),
            false
        )
    )
    // `ifEqual` — the runtime of minimal MeTTa's `(if-equal $a $b $then $else)`, emitted by
    // FunctionRewriter. Same shape as `unifyMatch` below minus the bindings: the two atoms are
    // INERT (hyperon does not reduce them either) and compared STRUCTURALLY, and the branches are
    // lambdas so the untaken one — often an `(Error …)` — is not evaluated.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "ifEqual",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/runtime/functions/JettaFunction;Lnet/singularity/jetta/runtime/functions/JettaFunction;)Ljava/util/List;",
                inertAtomParams = setOf(0, 1)
            ),
            ArrowType(
                GroundedType.ATOM,
                GroundedType.ATOM,
                ArrowType(GroundedType.ATOM, GroundedType.ATOM),
                ArrowType(GroundedType.ATOM, GroundedType.ATOM),
                SeqType(GroundedType.ATOM),
            ),
            true
        )
    )
    // `unifyMatch` — the runtime of minimal MeTTa's `(unify $a $b $then $else)`, emitted by
    // FunctionRewriter. Args 0-2 (the then-branch parameter names, and the two atoms to unify)
    // are INERT: hyperon declares `unify` as `(-> Atom Atom Atom Atom %Undefined%)`, so neither
    // side is reduced, and either side may be the pattern. Args 3-4 are lambdas so only the taken
    // branch is evaluated.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "unifyMatch",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/runtime/functions/JettaFunction;Lnet/singularity/jetta/runtime/functions/JettaFunction;)Ljava/util/List;",
                inertAtomParams = setOf(0, 1, 2)
            ),
            ArrowType(
                GroundedType.ATOM,
                GroundedType.ATOM,
                GroundedType.ATOM,
                ArrowType(GroundedType.ATOM, GroundedType.ATOM),
                ArrowType(GroundedType.ATOM, GroundedType.ATOM),
                SeqType(GroundedType.ATOM),
            ),
            true
        )
    )
}