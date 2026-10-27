package net.singularity.jetta.compiler.frontend.ir

data class FunctionDefinition(
    val name: String,
    override val params: List<Variable>,
    override var arrowType: ArrowType?,
    override val body: Atom,
    val annotations: MutableList<Atom> = mutableListOf(),
    override val position: SourcePosition? = null,
    /**
     * Indices of parameters the source declares literally as the meta-type `Atom`. It cannot be
     * read back off [arrowType]: `FunctionRewriter.asType()` also erases unknown types (`Number`,
     * `Nat`, user types) to `Atom`, and those must be reduced. `Context` passes this on as the
     * callee's `JvmMethod.templateAtomParams`.
     */
    val declaredAtomParams: Set<Int> = emptySet(),
    /**
     * Parameters declared with a meta-type (`Atom` or `Expression`) that are handed over UNEVALUATED
     * unconditionally, as hyperon hands a meta-typed argument: `FunctionRewriter.holdMetaParams`
     * has already wrapped every occurrence the body needs as a VALUE in `(__force …)`, so the call
     * site may pass the term as written. `Context` makes these the callee's inert parameters.
     */
    val heldAtomParams: Set<Int> = emptySet(),
) : FunctionLike {
    override val returnType: Atom?
        get() = arrowType?.types?.last()

    override var type: Atom? = arrowType

    override val id: Int = UniqueAtomIdGenerator.generate()

    val typedParameters: List<Variable>?
        get() = arrowType?.let { funcType ->
            params
                .zip(funcType.types.dropLast(1))
                .map {
                    it.first.type = it.second
                    it.first
                }
        }
}
