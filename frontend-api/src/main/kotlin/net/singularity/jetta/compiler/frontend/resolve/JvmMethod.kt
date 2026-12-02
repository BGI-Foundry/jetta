package net.singularity.jetta.compiler.frontend.resolve

data class JvmMethod(
    val owner: String,
    val name: String,
    val descriptor: String,
    val signature: String? = null,
    /**
     * Indices of `Atom`-typed parameters whose argument must reach the method unreduced. The JVM
     * descriptor cannot express this, so builtins that inspect the raw term (`get-type`) declare
     * it here and codegen quotes the argument instead of evaluating it. Ordinary `Atom` params
     * are reduced, then boxed.
     */
    val inertAtomParams: Set<Int> = emptySet(),
    /**
     * Indices of parameters a user function declares literally as the meta-type `Atom`, whose
     * argument is held unreduced only when it is a TEMPLATE — a term with a variable nothing in
     * scope binds (e.g. `filter-atom`'s `(> $v 1)`), so there is no value to compute.
     *
     * Weaker than [inertAtomParams] on purpose: the body uses such a parameter only as a value, so
     * evaluating a closed argument at the call site gives the same answer. A parameter the body
     * also uses as a term is held outright — see `FunctionDefinition.heldAtomParams`.
     */
    val templateAtomParams: Set<Int> = emptySet(),
    /**
     * Indices of the parameters where a builtin takes the TERM in the reference — declared `Atom`
     * or `Expression` there, and not evaluated by the builtin itself — beside [inertAtomParams].
     * Codegen still reduces such an argument; this only tells where a term a `let` binds stays one.
     */
    val termParams: Set<Int> = emptySet(),
)