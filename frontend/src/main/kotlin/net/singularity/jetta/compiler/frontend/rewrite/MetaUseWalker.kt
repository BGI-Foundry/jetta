package net.singularity.jetta.compiler.frontend.rewrite

import net.singularity.jetta.compiler.frontend.ir.*

/**
 * Tells, for each occurrence of a variable in a rule body, whether the body uses it as a TERM or
 * needs its VALUE. A meta-typed (`Atom`/`Expression`) parameter is held unreduced exactly where
 * its uses allow it — see `FunctionRewriter.heldMetaParams`.
 *
 * [isUserFunction] names the functions of the file being rewritten, whose held parameters are
 * term positions; [termParamsOf] gives the same for a builtin or a linked function.
 */
internal class MetaUseWalker(
    private val isUserFunction: (String) -> Boolean,
    private val isReducibleName: (String) -> Boolean,
    private val termParamsOf: (String) -> Set<Int>,
) {
    /**
     * Visit every variable occurrence of [atom], telling [onUse] whether it sits in a TERM position
     * (`true`) or a VALUE position, and rebuild the atom from what [onUse] returns — a parameter
     * [held] by a function of this file is a term position, like a builtin's inert one. [resultPos]:
     * the occurrence is (part of) what the function returns; with [atomResult] such an occurrence
     * is a term. A form that binds pattern variables is not descended — its variables are reported
     * through [onOpaque], so the parameter can be left on the existing path.
     */
    fun walkMetaUses(
        atom: Atom,
        resultPos: Boolean,
        atomResult: Boolean,
        held: Map<String, Set<Int>>,
        onOpaque: (String) -> Unit = {},
        onUse: (Variable, Boolean) -> Atom,
    ): Atom {
        fun walk(a: Atom, res: Boolean): Atom = walkMetaUses(a, res, atomResult, held, onOpaque, onUse)
        fun asTerm(a: Atom): Atom { a.variableNames().forEach { onOpaque(it) }; return a }
        return when (atom) {
            is Variable -> onUse(atom, resultPos && atomResult)
            is Expression -> {
                val atoms = atom.atoms
                val head = atoms.firstOrNull() ?: return atom
                val headName = head.operatorName()
                when {
                    headName == Predefined.QUOTE -> {
                        atoms.drop(1).forEach { sub -> termUses(sub, onUse) }
                        atom
                    }
                    headName == Predefined.IF && atoms.size == 4 ->
                        atom.copy(listOf(head, walk(atoms[1], false), walk(atoms[2], resultPos), walk(atoms[3], resultPos)))
                    headName == "let" && atoms.size == 4 && atoms[1] is Variable ->
                        atom.copy(listOf(head, atoms[1], walk(atoms[2], false), walk(atoms[3], resultPos)))
                    head is Variable -> atom.copy(listOf(head) + atoms.drop(1).map { walk(it, false) })
                    // `(eval $x)`: the runtime `eval` evaluates the term a variable holds, so the
                    // variable is a term. An expression argument is compiled, i.e. evaluated, first.
                    headName in EVAL_HEADS && atoms.size >= 2 && atoms[1] is Variable -> {
                        termUses(atoms[1], onUse)
                        atom.copy(listOf(head, atoms[1]) + atoms.drop(2).map { walk(it, false) })
                    }
                    // `(unifyMatch NAMES PATTERN VALUE (\ VARS THEN) (\ () ELSE))`, a lowered `unify`: the
                    // value is evaluated, the pattern binds, the branches are bodies.
                    headName == UNIFY_MATCH && atoms.size == 6 ->
                        atom.copy(listOf(head, atoms[1], asTerm(atoms[2]), walk(atoms[3], false), walk(atoms[4], resultPos), walk(atoms[5], resultPos)))
                    head is Special && head.value == Predefined.LAMBDA && atoms.size == 3 -> {
                        asTerm(atoms[1])
                        atom.copy(listOf(head, atoms[1], walk(atoms[2], resultPos)))
                    }
                    headName != null && (headName in PATTERN_BINDING_HEADS || headName.startsWith("match")) ->
                        asTerm(atom)
                    headName != null && head is Symbol && !(isUserFunction(headName) || isReducibleName(headName)) ->
                        // a data constructor: evaluated where it stands, element by element
                        atom.copy(atoms.map { walk(it, resultPos) })
                    head is Symbol || head is Special -> {
                        val inert = when {
                            head !is Symbol -> emptySet()
                            isUserFunction(headName!!) -> held[headName].orEmpty()
                            else -> termParamsOf(headName!!)
                        }
                        atom.copy(listOf(head) + atoms.drop(1).mapIndexed { i, arg ->
                            if (i in inert) { termUses(arg, onUse); arg } else walk(arg, false)
                        })
                    }
                    // a tuple headed by a number, a string, a nested expression: data
                    else -> atom.copy(atoms.map { walk(it, resultPos) })
                }
            }
            else -> atom
        }
    }

    private fun termUses(atom: Atom, onUse: (Variable, Boolean) -> Atom) {
        when (atom) {
            is Variable -> onUse(atom, true)
            is Expression -> atom.atoms.forEach { termUses(it, onUse) }
            else -> {}
        }
    }

    companion object {
        /**
         * Forms (as `FunctionRewriter` leaves them) that bind variables in a pattern of their own;
         * a held parameter inside one is not rewritten — see `FunctionRewriter.heldMetaParams`.
         * `match…` is matched by prefix.
         */
        internal val PATTERN_BINDING_HEADS = setOf(
            "let", "let*", "unify", UNIFY_MATCH, "letMatch", "case", "chain", Predefined.LAMBDA,
        )

        private const val UNIFY_MATCH = "unifyMatch"

        /** Minimal MeTTa's evaluation primitives: their runtime implementation evaluates a term. */
        private val EVAL_HEADS = setOf("eval", "evalc", "metta")
    }
}
