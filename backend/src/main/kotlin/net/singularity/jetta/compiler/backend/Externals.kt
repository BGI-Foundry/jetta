package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.ArrowType
import net.singularity.jetta.compiler.frontend.ir.GroundedType
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.ResolvedSymbol
import net.singularity.jetta.compiler.frontend.ir.SeqType
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.resolve.JvmMethod
import org.objectweb.asm.Type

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
                // The reference interpreter's name, bang included — hyperon's stdlib documents
                // `println!` and nothing called `println`. Registered under the bare name, every
                // hyperon-written `(println! …)` was an unresolved head and compiled as inert data:
                // silent, undiagnosed, exit 0. See IO.
                name = "println!",
                // Returns the unit expression `()`, not void: the reference stdlib sequences prints
                // as `(let () (println! …) NEXT)`, and a void result has nothing to hand a value
                // position (`boxIfNeeded` met `Unit` and crashed the compiler).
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
    // The `_assert-results-are-*` family — the grounded comparison every `assertEqual*` in
    // hyperon's `stdlib.metta` is built on, and what lets the library's own `assertAlphaEqual*`
    // definitions run at all. Registered as one group, as the reference registers them
    // (`lib/src/metta/runner/stdlib/debug.rs`), rather than growing a Kotlin twin of each of the
    // eight `assert*` entry points that call them.
    //
    // Both result bags are ANY: each reaches the call as a chain-bound variable holding what
    // `(metta (collapse …) %Undefined% $space)` answered, which is a result `List` and not an
    // Atom. The ASSERT TERM is inert ATOM — it is the caller's own self-application, since
    // `assertAlphaEqualToResult`'s body passes `(assertAlphaEqualToResult $actual $expected-results)`
    // for the error message, so reducing it re-enters the assert and recurses until the stack
    // ends. That is precisely what `--stdlib d5_auto_types.metta` did before this.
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
                // `chain`, which is a value position (`println!` is typed this way for the same
                // reason).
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
                // Space arg is Object (not String) so `match` works INDIRECTLY too — when the
                // space arrives through a variable as an Atom (e.g. a match-single wrapper),
                // not just as a baked-in name String. Pattern arg is Atom (not Expression) so
                // a bare-variable match-all pattern `(match &kb $x $x)` is legal.
                // JettaProgram.match resolves the space name and dispatches on the pattern shape.
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;"
            ),
            ArrowType(GroundedType.ANY, GroundedType.ATOM, GroundedType.ATOM, SeqType(GroundedType.ATOM)),
            true
        )
    )
    // `matchReduce` — same shape as `match`, but each result is run through the runtime
    // grounded-op reducer (see JettaProgram.matchReduce). The rewriter routes a `match` whose
    // TEMPLATE is a grounded-operator expression (`(- $y $x)`) here so the substituted
    // template is evaluated (→ 0.8) rather than returned inert.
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
    // `matchReduceTemplate` — as above, but the TEMPLATE is reduced applicatively (arguments
    // first, then the head) instead of one step at a time. The rewriter routes a template whose
    // nested calls are written over the match's own pattern variables here: those variables are
    // captured into the template lambda before the match runs, so the compiled path calls them
    // unbound (see JettaProgram.matchReduceTemplate).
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
    // `empty` — the empty non-deterministic bag (zero results); prunes a branch. No args,
    // multivalued (returns a List).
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
    // `unique` — non-determinism barrier that dedupes the bag (see BARRIER_FUNCTIONS). Consumes
    // the whole bag (an Object) and returns the distinct results (multivalued → List).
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
    // `__unquote` — strip one `quote` layer; the runtime half of a Form-2 pattern-`let`
    // `(let (quote $v) VAL BODY)` (LetRewriter lowers it to `(let $v (__unquote VAL) BODY)`).
    // Param is ANY so the argument (e.g. `(render $e)`) IS reduced before the quote is stripped.
    //
    // Internal, under its own name: the user-level `unquote` is the library's
    // `(= (unquote (quote $atom)) $atom)`. A source `quote` keeps its wrapper, so that pattern
    // matches, and `(unquote 42)` stays inert as in hyperon (he_quoting).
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
    // Space mutation built-ins. First arg is the space (an ATOM in the arrow type; `&self`
    // lowers to the module's space-name String at the call site, exactly like `match`). The
    // atom arg is typed ATOM so the resolver does NOT reduce it — `add-atom` stores data
    // verbatim (hyperon's `add-reduct` is the reducing variant). `add-atom`/`remove-atom`
    // return the unit atom `()` (an ATOM value, as in hyperon — NOT void: a void/UNIT
    // return can't be unboxed when the call is nested in a lambda-lifted context); not
    // multivalued. `get-atoms` returns the space's atom bag (multivalued).
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "add-atom",
                // The space is Object, like `match`'s: it can arrive INDIRECTLY, as the value of a
                // variable rather than a literal `&name` lowered to a String. `JettaProgram`
                // resolves either shape through `resolveSpaceName`. The reference stdlib passes it
                // that way throughout — `(= (add-reduct $dst $atom) (add-atom $dst $atom))` — and a
                // `String` parameter rejected the `Atom` at CLASS LOAD, taking the class with it.
                descriptor = "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                // The atom is stored AS WRITTEN — the reference declares it `Atom`. Evaluated, a
                // rule's body ran at the add: `(= (fib $N) (if (< $N 2) …))` compared a free `$N`.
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
    // `import!` — runtime, order-sensitive module import (hyperon semantics; see
    // JettaProgram.import!). The space arg is Object so `&self`/`&kb` bake to a name String
    // at the call site exactly like `match`; the module arg is ATOM so the bare module
    // Symbol is NOT reduced (it names a module, not a value). Returns the unit atom `()`;
    // single-valued. Frontend keeps the `(import! …)` Run (ImportResolutionPass no longer
    // strips it) so it reaches codegen as an ordinary system call.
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
    // The reference stdlib's `*-math` family plus `min-atom`/`max-atom`
    // ([net.singularity.jetta.runtime.MathOps]). Every parameter is ATOM rather than DOUBLE:
    // the answers are not type-uniform (`(abs-math -5)` is `5`, `(sqrt-math 9)` is `3.0`), and
    // an ATOM slot is also what lets a non-numeric operand reach the method so it can answer
    // the reference's `(Error … (BadArgType 1 Number String))` instead of failing to verify.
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
    // The multiset operations over expressions
    // ([net.singularity.jetta.runtime.AtomSetOps]). ATOM parameters: the operand is a data
    // expression like `(a b c d d)`, which must arrive un-evaluated — read as an application
    // its head `a` means nothing.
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
    // `(cdr-atom (a b c))` → `(b c)`). Argument is ATOM so a bound list variable arrives as
    // its Expression value; result is an Atom (an element, or a tail Expression). Pure and
    // single-valued.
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
    // `get-type` — infer the MeTTa type of its argument. The argument is ATOM (unreduced) so an
    // application `(+ 5 "4")` reaches the engine as an inert Expression and is TYPE-checked rather
    // than evaluated. Returns a bag (`List`): a singleton with the type, or EMPTY when ill-typed
    // (the `()` empty-set result the suite asserts). Modelled on `get-atoms` — `SeqType(ATOM)`
    // return + multivalued so the List composes as a result bag. Impure (reads the `:` facts in
    // the space), so excluded from memoization in Emitter.impureGrounded.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "get-type",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Ljava/util/List;",
                // The argument must reach the type engine FULLY inert: a reducible application like
                // `(drop (Cons 1 Nil))` or a constructor `(Cons 0 (Cons 1 Nil))` is type-checked as
                // the un-reduced term, not evaluated first. Only `get-type` opts in — assertEqual /
                // add-atom / match NEED their args reduced, so they keep the default behavior.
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
    // `get-type-space` — `get-type` against a named space. Space arg is Object (the baked
    // `&`-name String convention every space-taking builtin reads); the atom arg is inert ATOM
    // for the same reason as `get-type` — it is type-checked as written, not evaluated.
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
    // `get-doc` / `help!` — documentation. The argument is ATOM (unreduced) so a documented
    // symbol arrives as its Symbol and an application `(f a b)` as an inert Expression; get-doc
    // queries the `@doc`/`:` facts in `&self` and returns a `@doc-formal` structure (or `Empty`),
    // help! prints it. Both read the space / print, so impure (not memoizable).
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
    // `set-watermark!` — ordered-top-level-semantics per-run prologue (compiler-internal; emitted
    // only by FunctionRewriter.mkMain, never by users). Takes a `Grounded<Int>` fact-count (ATOM
    // param so the literal passes through un-reduced) and sets JettaProgram.currentWatermark, so a
    // run's `get-type`/`get-doc`/`typeCheckError` see only facts declared above it. Impure (side
    // effect), so listed in Emitter.impureGrounded.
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
    // arrive as the literal. Answers the unit atom, so a top-level `!(pragma! …)` is a unit-valued
    // run like the reference's. Registered at all because it was previously an unresolved head:
    // `!(pragma! type-check auto)` compiled to inert data and set nothing (d5 passed BECAUSE of
    // that). Impure, so listed in Emitter.impureGrounded. See Pragmas for what is acted on.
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
    // `nop` — run the argument, discard its value, yield `()`. ANY param so the argument is
    // REDUCED (the effect happens); the unit result is what makes `!(nop (change-state! …))` a
    // unit-valued top-level run in the hyperon test scripts.
    //
    // NOT a duplicate to delete, though the library defines `nop` too: it defines it at TWO
    // arities, `(= (nop) ())` and `(= (nop $x) ())`, and one name compiles to one function whose
    // parameters come from its first clause — so the library's `nop` is the nullary one and its
    // unary clause is a dead branch. This builtin is what serves `(nop x)`; it can go once a name
    // may carry clauses of several arities.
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
            // The new value is ANY, so it is REDUCED before being stored: hyperon's signature is
            // `(-> (StateMonad $t) $t (StateMonad $t))` — the second parameter is a value, not a
            // meta-Atom. With ATOM here `(change-state! $x (+ (get-state $x) 1))` stored the
            // unevaluated expression, which (since it mentions `$x`) made the cell contain itself.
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
    // msort — sort a tuple (typically the result of `collapse`) into a canonical order so a
    // nondeterministic bag can be compared against a literal. ANY param → the argument is
    // reduced (the `collapse` runs) before sorting; single-valued (returns one Atom).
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
    // eval — the JIT-eval primitive. `(eval (quote EXPR))` hands the inert EXPR to
    // JettaJit, which compiles+loads+invokes it at call time and returns the result bag.
    // The argument must arrive as DATA (hence `quote`): the param type Atom keeps the
    // resolver from reducing it at the call site. Multivalued — returns a List<Atom>.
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
    // `letMatch` — the runtime of MeTTa's Form-2 pattern-`let` (`(let (List $t) VALUE BODY)`),
    // emitted by LetRewriter. The pattern (arg 0) is ATOM so it arrives as unreduced data
    // (`$t` a Variable); the value (arg 1) is ANY so its RHS is evaluated (e.g. `get-type`); the
    // body (arg 2) is a lambda over the pattern's variables. Multivalued (`SeqType`) so it
    // composes with the surrounding result-bag semantics. See JettaProgram.letMatch.
    context.addSystemFunction(
        ResolvedSymbol(
            JvmMethod(
                owner = "net/singularity/jetta/runtime/JettaProgram",
                name = "letMatch",
                descriptor = "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;Ljava/lang/Object;Lnet/singularity/jetta/runtime/functions/JettaFunction;)Ljava/util/List;",
                // The pattern is DATA and must reach the matcher exactly as written. Without this
                // it took the ordinary `emitAtom` path, where a VARIABLE-HEADED pattern —
                // `($head $tail)`, the dominant shape in the reference stdlib — is compiled as a
                // var-head DISPATCH call (`JettaCallSite`) instead of an inert Expression: the
                // "pattern" was dispatched at runtime and `letMatch` unified against its result,
                // so every such match silently produced an empty bag. A symbol-headed pattern
                // (`(P $a $b)`) escaped only because an unresolved Symbol head already lands on
                // the data-constructor path.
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
    // terms as written. `atom-subst` — plain substitution; written natively because the reference
    // definition relies on `chain` binding the variable that a VALUE names, which our `chain`→`let`
    // lowering cannot express, so this shadows that rule. Both scalar.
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
    // threads explicitly into `metta` / `get-type-space` / `add-atom`. No args; answers with a
    // Symbol naming the space, the form every space-taking builtin already accepts. Scalar.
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
    // it `add-atoms` / `add-reducts` / `for-each-in-atom`). All six arguments are INERT: two of
    // them are VARIABLES naming the slots of the operation TEMPLATE, so `(+ $a $b)` must arrive as
    // data rather than as arithmetic over unbound variables. Multivalued — a step that yields
    // several results forks the fold. See JettaProgram._minimal-foldl-atom.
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
    // argument is INERT so `(get-metatype (+ 1 2))` is `Expression`, not the metatype of `3`.
    // Scalar: exactly one metatype per atom.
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
    // branch is evaluated. Multivalued (`SeqType`) like `letMatch`, so the branch result composes
    // with the surrounding result bag. See JettaProgram.unifyMatch.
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