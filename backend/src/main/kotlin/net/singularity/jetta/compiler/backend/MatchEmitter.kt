package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Label
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * A function body that is a Match: the scalar if-else chain or the multivalued result bag, clause
 * guards and destructuring, and the non-reduction fallback.
 */
internal class MatchEmitter(scope: EmitScope) : EmitScope by scope {
    /**
     * Relational-dispatch prologue for a Match mixing a guarded clause (`(Mortal Socrates)`) with a
     * wildcard clause (`(Mortal $x)`): a free-variable argument would fail the guard and be
     * swallowed by the wildcard, losing the clause it unifies with. `reduceRelationalIfFree`
     * returns the relational bag when an argument is an unbound Variable, else null for normal
     * dispatch; a non-null bag is returned after popping the frame. Other shapes keep their paths.
     */
    private fun maybeEmitRelationalPrologue(mv: LocalVariablesSorter, match: Match) {
        val funcName = (function as? FunctionDefinition)?.name ?: return
        val hasGuarded = match.branches.any { it.cond != null }
        val hasWildcard = match.branches.any { it.cond == null }
        if (!hasGuarded || !hasWildcard) return

        mv.visitLdcInsn(moduleSpaceName)
        mv.visitLdcInsn(funcName)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_CALL_SITE,
            "reduceRelationalIfFree",
            "(Ljava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)Ljava/util/List;",
            false
        )
        val proceed = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitJumpInsn(Opcodes.IFNULL, proceed)
        emitPop(mv) // balance the entry Matcher.push() before the early return
        mv.visitInsn(Opcodes.ARETURN)
        mv.visitLabel(proceed)
        mv.visitInsn(Opcodes.POP) // discard the null; fall through to functional dispatch
    }

    internal fun emitMatch(mv: LocalVariablesSorter, match: Match) {
        // A Match in a function not marked multivalued has at most one matching branch: it
        // compiles to a scalar if-else chain, with no List and no map?/flat-map? composition.
        if ((function as? FunctionDefinition)?.isMultivalued() == false) {
            emitScalarMatch(mv, match)
            return
        }
        maybeEmitRelationalPrologue(mv, match)
        emitLineNumber(match)
        val returnType = match.returnType
            ?: match.branches.firstNotNullOfOrNull { it.body.type }
            ?: GroundedType.ATOM
        emitLoadInt(match.branches.size)
        mv.visitTypeInsn(Opcodes.NEW, "java/util/ArrayList")
        val resultVar = mv.newLocal(Type.getObjectType("java/util/ArrayList"))
        mv.visitInsn(Opcodes.DUP)
        mv.visitMethodInsn(Opcodes.INVOKESPECIAL, "java/util/ArrayList", "<init>", "()V", false)
        mv.visitTypeInsn(Opcodes.CHECKCAST, "java/util/List")
        mv.visitVarInsn(Opcodes.ASTORE, resultVar)

        // Non-reduction fallback: if no clause head unifies, `(f a…)` stays itself, which differs
        // from reducing to the empty result. So the trigger is a `matched` flag (set when any
        // branch's guards pass), not result.isEmpty(). Needed only for a named function with
        // some guarded branch, by a cond or by rule visibility (sourceOrdinal >= 0).
        val funcName = (function as? FunctionDefinition)?.name
        val matchedVar = if (funcName != null &&
            match.branches.any { it.cond != null || it.sourceOrdinal >= 0 }
        ) {
            val v = mv.newLocal(Type.BOOLEAN_TYPE)
            mv.visitInsn(Opcodes.ICONST_0)
            mv.visitVarInsn(Opcodes.ISTORE, v)
            v
        } else -1

        match.branches.forEach { branch -> emitMatchBranch(mv, branch, returnType, resultVar, matchedVar) }

        if (matchedVar >= 0) {
            val skip = Label()
            mv.visitVarInsn(Opcodes.ILOAD, matchedVar)
            mv.visitJumpInsn(Opcodes.IFNE, skip)
            emitNonReductionFallback(mv, funcName!!, resultVar)
            mv.visitLabel(skip)
        }

        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        emitPop(mv)
        mv.visitInsn(Opcodes.ARETURN)
    }

    /**
     * Scalar Match: an if-else chain over the branches, each returning its body via the
     * `doReturn` path (an `if` body fans out into per-arm returns, so no join is needed).
     */
    private fun emitScalarMatch(mv: LocalVariablesSorter, match: Match) {
        emitLineNumber(match)
        match.branches.forEach { branch -> emitScalarMatchBranch(mv, branch) }
        emitScalarNoMatchFallback(mv)
    }

    private fun emitScalarMatchBranch(mv: LocalVariablesSorter, branch: MatchBranch) =
        emitBranch(mv, branch) {
            val prev = scalarReturnCoercion
            scalarReturnCoercion = true
            emitAtom(mv, branch.body, null, doReturn = true)
            scalarReturnCoercion = prev
        }

    /**
     * One clause of a Match, shared by the scalar and multivalued paths: its guards, then
     * [FunctionEmitter.emitBody] with the clause's destructured bindings in scope. A failed guard skips the body.
     */
    private fun emitBranch(mv: LocalVariablesSorter, branch: MatchBranch, emitBody: () -> Unit) {
        val elseLabel = Label()
        emitBranchGuard(mv, branch, elseLabel)
        val savedLocals = enterDestructuring(mv, branch)
        emitBody()
        restoreDestructuring(savedLocals)
        // elseLabel is a jump target when EITHER a cond guard OR a visibility guard was emitted.
        if (branch.cond != null || branch.sourceOrdinal >= 0) mv.visitLabel(elseLabel)
    }

    /**
     * No branch of a scalar Match matched: a reference return answers the inert
     * `(funcName args…)`; a primitive return cannot hold it, so throw.
     */
    private fun emitScalarNoMatchFallback(mv: LocalVariablesSorter) {
        val returnType = function.returnType
        val funcName = (function as? FunctionDefinition)?.name
        if (funcName != null && !(returnType is GroundedType && returnType.isGroundedValue())) {
            mv.visitLdcInsn(funcName)
            emitParamArgsArray(mv)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.JETTA_CALL_SITE,
                "nonReduced",
                "(Ljava/lang/String;[Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Expression;",
                false
            )
            emitReturn(mv)
        } else {
            mv.visitTypeInsn(Opcodes.NEW, "java/lang/RuntimeException")
            mv.visitInsn(Opcodes.DUP)
            mv.visitLdcInsn("no matching clause for ${funcName ?: "<anonymous>"}")
            mv.visitMethodInsn(
                Opcodes.INVOKESPECIAL,
                "java/lang/RuntimeException",
                "<init>",
                "(Ljava/lang/String;)V",
                false
            )
            mv.visitInsn(Opcodes.ATHROW)
        }
    }

    /**
     * Multivalued non-reduction fallback (see [emitMatch]): rebuild `(funcName args…)` and add
     * [net.singularity.jetta.runtime.functions.JettaCallSite.reduceOrInert]'s bag to the result.
     * That tries space `(= (funcName args…) $r)` unification first, which can bind free-variable
     * arguments the compiled path cannot, and answers the inert term only when no rule unifies.
     */
    private fun emitNonReductionFallback(mv: LocalVariablesSorter, funcName: String, resultVar: Int) {
        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        mv.visitLdcInsn(moduleSpaceName)
        mv.visitLdcInsn(funcName)
        emitParamArgsArray(mv)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            RuntimeNames.JETTA_CALL_SITE,
            "reduceOrInert",
            "(Ljava/lang/String;Ljava/lang/String;[Ljava/lang/Object;)Ljava/util/List;",
            false
        )
        mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "addAll", "(Ljava/util/Collection;)Z", true)
        mv.visitInsn(Opcodes.POP)
    }

    /**
     * Emit a branch guard: resolve caller bindings on Atom params, evaluate the branch
     * condition, and jump to [elseLabel] if it fails. No-op for an unconditional branch.
     * Shared by the multivalued (List) and scalar Match code paths.
     */
    private fun emitBranchGuard(mv: LocalVariablesSorter, branch: MatchBranch, elseLabel: Label) {
        // Skip a clause whose `=` rule is declared below the running `!`-form (hyperon's
        // interleaved semantics). Only rules preceded by a run have ordinal >= 0. Checked before
        // the cond guard so a hidden rule never evaluates its pattern.
        if (branch.sourceOrdinal >= 0) {
            mv.visitLdcInsn(branch.sourceOrdinal)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.JETTA_PROGRAM,
                "isRuleVisible",
                "(I)Z",
                false
            )
            mv.visitJumpInsn(Opcodes.IFEQ, elseLabel)
        }
        val cond = branch.cond ?: return
        emitLineNumber(cond)
        // Resolve Atom params against the caller's bindings before testing the condition.
        for (param in function.params) {
            if (param.type != GroundedType.ATOM) continue
            val slot = function.getParameterIndex(param) // a long or double before it takes two
            mv.visitVarInsn(Opcodes.ALOAD, slot)
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.MATCHER,
                "resolveBinding",
                "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                false
            )
            mv.visitVarInsn(Opcodes.ASTORE, slot)
        }
        val label = Label()
        operators.emitBooleanExpr(mv, cond, label)
        mv.visitLabel(label)
        mv.visitInsn(Opcodes.ICONST_1)
        mv.visitJumpInsn(Opcodes.IF_ICMPNE, elseLabel)
    }

    /**
     * Extract this branch's destructured bindings into fresh local slots registered in
     * [destructuredLocals]; returns the previous map for [restoreDestructuring].
     */
    private fun enterDestructuring(mv: LocalVariablesSorter, branch: MatchBranch): Map<String, Int> {
        val savedLocals = destructuredLocals.toMap()
        for (binding in branch.destructuredBindings) {
            val localSlot = mv.newLocal(Type.getObjectType("net/singularity/jetta/compiler/frontend/ir/Atom"))
            mv.visitVarInsn(Opcodes.ALOAD, binding.paramIndex)
            for (pathIndex in binding.extractionPath) {
                mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
                mv.visitMethodInsn(
                    Opcodes.INVOKEVIRTUAL,
                    "net/singularity/jetta/compiler/frontend/ir/Expression",
                    "getAtoms",
                    "()Ljava/util/List;",
                    false
                )
                emitLoadInt(mv, pathIndex)
                mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "get", "(I)Ljava/lang/Object;", true)
                mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Atom")
            }
            mv.visitVarInsn(Opcodes.ASTORE, localSlot)
            destructuredLocals[binding.syntheticName] = localSlot
        }
        return savedLocals
    }

    private fun restoreDestructuring(savedLocals: Map<String, Int>) {
        destructuredLocals.clear()
        destructuredLocals.putAll(savedLocals)
    }

    private fun emitMatchBranch(
        mv: LocalVariablesSorter,
        branch: MatchBranch,
        resultType: Atom,
        resultVar: Int,
        matchedVar: Int,
    ) = emitBranch(mv, branch) {
        mv.visitVarInsn(Opcodes.ALOAD, resultVar)
        emitAtom(mv, branch.body, null, false)

        // A List (SeqType) body is flattened into the result.
        if (branch.body.type is SeqType) {
            mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "addAll", "(Ljava/util/Collection;)Z", true)
        } else {
            val bodyType = branch.body.type
            if (resultType is GroundedType && resultType.isGroundedValue() &&
                !(bodyType is GroundedType && bodyType.isGroundedValue())
            ) {
                // An Atom body (e.g. `$n` in `(= (ev (Lit $n)) $n)`) into a bag of primitives:
                // store the Grounded's boxed value.
                mv.visitTypeInsn(Opcodes.CHECKCAST, Type.getInternalName(Grounded::class.java))
                mv.visitMethodInsn(
                    Opcodes.INVOKEVIRTUAL,
                    Type.getInternalName(Grounded::class.java),
                    "getValue",
                    "()Ljava/lang/Object;",
                    false
                )
            } else {
                // A Long body (`(+ $x 1)`) in a bag of the declared `Int`s, and the like.
                emitPrimitiveNumberConversion(mv, stackShapeType(branch.body), resultType)
                emitBoxingIfNeeded(resultType)
            }
            mv.visitMethodInsn(Opcodes.INVOKEINTERFACE, "java/util/List", "add", "(Ljava/lang/Object;)Z", true)
        }
        mv.visitInsn(Opcodes.POP)

        if (matchedVar >= 0) {
            // The guards passed: suppress the non-reduction fallback, however many results
            // the body produced.
            mv.visitInsn(Opcodes.ICONST_1)
            mv.visitVarInsn(Opcodes.ISTORE, matchedVar)
        }
    }
}
