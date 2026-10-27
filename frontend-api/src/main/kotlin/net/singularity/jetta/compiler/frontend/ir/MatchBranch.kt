package net.singularity.jetta.compiler.frontend.ir

data class MatchBranch(
    val cond: Expression?,
    val body: Atom,
    val destructuredBindings: List<DestructureBinding> = emptyList(),
    /**
     * Position among `&self` facts (== runtime storeIndex) of the `=` rule this branch came from;
     * `-1` means always visible (no `!`-run precedes the rule, or not a top-level rule). When
     * `>= 0`, codegen guards the branch against `JettaProgram.currentWatermark`, so a run declared
     * above the rule does not see it, as in hyperon.
     */
    val sourceOrdinal: Int = -1,
)