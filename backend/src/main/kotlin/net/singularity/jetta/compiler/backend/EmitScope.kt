package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Label
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * What every part of a function's emission shares: the method being written, the function it
 * compiles, the per-method state, the parts themselves, and small stack-level helpers.
 */
internal interface EmitScope {
    val mv: LocalVariablesSorter
    val function: FunctionLike
    /**
     * Name of the module being compiled (the string `__main` passes to `JettaProgram.init`).
     * Baked in at every `&self` reference so the runtime registry resolves the owner space
     * without a thread-local "current" space.
     */
    val moduleSpaceName: String
    /** Internal name of the class owning this method and its lambda body methods (indy sites). */
    val enclosingClassInternalName: String
    /**
     * Top-level functions with an explicit `(: f (-> …))` declaration in this module's space.
     * Only these get the eval-time type-check prologue ([TypeGuardEmitter.maybeEmitTypeCheckPrologue]),
     * so untyped hot code pays no per-call check.
     */
    val declaredTypeNames: Set<String>
    /**
     * Names whose `:` declaration is an arrow. A quoted application headed by one of them is an
     * INERT application — data with a declared shape — and is type-checked where it is built
     * ([ValueEmitter.maybeEmitInertTypeCheck]).
     */
    val declaredArrowNames: Set<String>

    /** Local slots of the destructured bindings of the Match clause being emitted, by name. */
    val destructuredLocals: MutableMap<String, Int>

    /**
     * Set only while emitting a scalar-Match branch body (and its nested if-arms): the `doReturn`
     * path then coerces the value to the function's return type. Other return sites already leave
     * a correctly-typed value; coercing there would double-unwrap.
     */
    var scalarReturnCoercion: Boolean

    /**
     * Whether the body touches the thread-local binding stack (`Matcher`). If not, the per-call
     * push/pop frame is a no-op and is elided.
     */
    val usesMatcher: Boolean

    val values: ValueEmitter
    val calls: CallEmitter
    val operators: OperatorEmitter
    val matches: MatchEmitter
    val guards: TypeGuardEmitter

    /** Emits [atom]; the entry point every part recurses through ([FunctionEmitter.emitAtom]). */
    fun emitAtom(
        mv: LocalVariablesSorter,
        atom: Atom,
        exit: Label?,
        doReturn: Boolean,
        needBoxing: Boolean = false
    )

    fun emitLoadInt(value: Int) = emitLoadInt(mv, value)

    fun emitLoadBoolean(value: Boolean) {
        when (value) {
            false -> mv.visitInsn(Opcodes.ICONST_0)
            true -> mv.visitInsn(Opcodes.ICONST_1)
        }
    }

    fun emitLineNumber(atom: Atom) {
        atom.position?.let {
            val label = Label()
            mv.visitLabel(label)
            mv.visitLineNumber(it.start.line, label)
        }
    }

    /**
     * Build an `Object[]` of the call's arguments: primitives boxed, Atom params through
     * `Matcher.resolveBinding` (caller free variables appear as their values), others raw.
     */
    fun emitParamArgsArray(mv: LocalVariablesSorter) {
        emitLoadInt(function.params.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        function.params.forEachIndexed { i, param ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            val slot = function.getParameterIndex(param) // a long or double takes two slots
            when (val t = param.type) {
                GroundedType.INT, GroundedType.BOOLEAN -> {
                    mv.visitVarInsn(Opcodes.ILOAD, slot); emitBoxingIfNeeded(t)
                }
                GroundedType.LONG -> { mv.visitVarInsn(Opcodes.LLOAD, slot); emitBoxingIfNeeded(t) }
                GroundedType.DOUBLE -> { mv.visitVarInsn(Opcodes.DLOAD, slot); emitBoxingIfNeeded(t) }
                GroundedType.ATOM -> {
                    mv.visitVarInsn(Opcodes.ALOAD, slot)
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC,
                        RuntimeNames.MATCHER,
                        "resolveBinding",
                        "(Lnet/singularity/jetta/compiler/frontend/ir/Atom;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;",
                        false
                    )
                }
                else -> mv.visitVarInsn(Opcodes.ALOAD, slot)
            }
            mv.visitInsn(Opcodes.AASTORE)
        }
    }

    /**
     * Coerce the value about to be returned (a body or if-arm) to this function's return type.
     * Scalar functions and lambdas only; the multivalued path returns a List.
     *
     *  - reference return, primitive on the stack → wrap in a Grounded;
     *  - primitive return, reference on the stack → unwrap;
     *  - in a scalar-Match body, Int where Double is returned → widen;
     *  - otherwise nothing.
     */
    fun coerceForReturn(atom: Atom) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        val bt = atom.type ?: return
        val rtIsValue = rt is GroundedType && rt.isGroundedValue()
        // A multivalued call leaves its bag whatever its element type says: a lambda returning
        // `(loop …)` of a multivalued `loop` returns that List as its reference result.
        if (!rtIsValue && stackShapeType(atom) == GroundedType.LIST) return
        // A number of unknown kind on either side converts by its own rules.
        if (emitNumberConversion(mv, stackShapeType(atom) ?: bt, rt)) return
        val btIsValue = bt is GroundedType && bt.isGroundedValue()
        // The real JVM shape, not the node's type: a lambda call typed Any/Atom may already be
        // unboxed to a primitive (see [stackShapeType]).
        val stackIsRef = stackShapeType(atom)?.isGroundedValue() != true
        when {
            !rtIsValue && btIsValue -> wrapValueOnStackInGrounded(bt as GroundedType)
            // A Bool goes through isTruthy, since the reference may be a Symbol, a
            // Grounded<Boolean> or a boxed Boolean; numbers through a Grounded unwrap.
            rtIsValue && stackIsRef ->
                if (rt == GroundedType.BOOLEAN) {
                    mv.visitMethodInsn(
                        Opcodes.INVOKESTATIC, RuntimeNames.JETTA_PROGRAM,
                        "isTruthy", "(Ljava/lang/Object;)Z", false
                    )
                } else {
                    unwrapGroundedToPrimitive(mv, rt as GroundedType)
                }
            // Only a scalar-Match body is known to leave a raw primitive here.
            // A primitive number of another kind than returned: Int and Long convert (a literal
            // is a Long, a declared Int is an int); in a scalar-Match body, Int also widens to Double.
            rtIsValue && btIsValue && bt != rt -> {
                val integral = setOf(GroundedType.INT, GroundedType.LONG)
                if (scalarReturnCoercion || (bt in integral && rt in integral)) {
                    emitPrimitiveNumberConversion(mv, bt, rt)
                }
            }
            else -> { /* representations already match — return as-is */ }
        }
    }

    /** Box the primitive on top of the stack and wrap it in a `Grounded` (a valid Atom). */
    fun wrapValueOnStackInGrounded(type: GroundedType) {
        emitBoxingIfNeeded(type)
        val tmp = mv.newLocal(Type.getObjectType("java/lang/Object"))
        mv.visitVarInsn(Opcodes.ASTORE, tmp)
        emitNewGrounded(mv) { mv.visitVarInsn(Opcodes.ALOAD, tmp) }
    }

    fun emitBoxingIfNeeded(type: Atom) {
        boxJvmPrimitive(mv, type.primitiveJvmType() ?: return)
    }

    fun emitReturn(mv: MethodVisitor) {
        // Only balance the entry push when this function actually established a frame.
        if (usesMatcher) {
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC,
                RuntimeNames.MATCHER,
                "pop",
                "()V",
                false
            )
        }
        if ((function as? FunctionDefinition)?.isMultivalued() == true) {
            mv.visitInsn(Opcodes.ARETURN)
            return
        }
        when (function.returnType) {
            GroundedType.INT, GroundedType.BOOLEAN -> mv.visitInsn(Opcodes.IRETURN)
            GroundedType.LONG -> mv.visitInsn(Opcodes.LRETURN)
            GroundedType.DOUBLE -> mv.visitInsn(Opcodes.DRETURN)
            GroundedType.UNIT -> mv.visitInsn(Opcodes.RETURN)
            // Reference returns (including ArrowType) share ARETURN.
            GroundedType.EXPRESSION -> {
                narrowReturnToExpression(mv)
                mv.visitInsn(Opcodes.ARETURN)
            }
            GroundedType.ATOM,
            GroundedType.LIST,
            GroundedType.STRING,
            GroundedType.SPACE,
            GroundedType.ANY,
            GroundedType.NUMBER,
            GroundedType.NOTHING,
            is SeqType,
            is ArrowType -> mv.visitInsn(Opcodes.ARETURN)
            else -> TODO("type=${function.returnType} of $function")
        }
    }

    /**
     * Return-side twin of [CallEmitter.narrowArgumentToExpression]: `CHECKCAST` a body statically typed
     * `Atom`/`Any` under a declared `Expression` return (e.g. stdlib's `cdr-atom`), or the
     * method fails verification.
     */
    fun narrowReturnToExpression(mv: MethodVisitor) {
        val bodyType = function.body.type
        if (bodyType == GroundedType.EXPRESSION) return
        if (bodyType is SeqType) return
        if (bodyType is GroundedType && bodyType.isGroundedValue()) return
        mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
    }

    /**
     * The [GroundedType] `emitAtom(operand, doReturn=false)` actually leaves on the stack, which
     * is not always `operand.type`: [CallEmitter.emitLambdaCall] and [CallEmitter.emitInlineLambdaCall] unbox to the
     * arrow's/lambda's return type even when the node is typed `Any`/`Atom`. Must mirror the
     * value-shaping in [FunctionEmitter.emitAtom].
     */
    fun stackShapeType(operand: Atom): GroundedType? {
        if (operand is Expression) {
            // A multivalued call leaves a `List` whatever its element type says.
            if (operand.resolved?.isMultiValued == true) return GroundedType.LIST
            val head = operand.atoms.firstOrNull()
            if (head is Variable && head.type is ArrowType)
                return (head.type as ArrowType).types.last() as? GroundedType
            if (head is Lambda) return head.returnType as? GroundedType
        }
        return operand.type as? GroundedType
    }

    /**
     * Wrap a returned arithmetic primitive in a `Grounded` when the function returns a reference
     * (e.g. the lift `(\ ($v:Atom) (+ $v 1))`). The arithmetic paths return without reaching
     * [coerceForReturn], so this mirrors its wrapping branch.
     */
    fun boxPrimitiveForReferenceReturn(type: GroundedType) {
        (function as? FunctionDefinition)?.let { if (it.isMultivalued()) return } // List path
        val rt = function.returnType ?: return
        if (rt is GroundedType && rt.isGroundedValue()) return
        if (!type.isGroundedValue()) return
        wrapValueOnStackInGrounded(type)
    }
}

/** The [EmitScope] of one method: its state, and the parts wired to it by [FunctionEmitter]. */
internal class EmitContext(
    override val mv: LocalVariablesSorter,
    override val function: FunctionLike,
    override val moduleSpaceName: String,
    override val enclosingClassInternalName: String,
    override val declaredTypeNames: Set<String>,
    override val declaredArrowNames: Set<String>,
) : EmitScope {
    override val destructuredLocals = mutableMapOf<String, Int>()
    override var scalarReturnCoercion = false
    override val usesMatcher: Boolean = computeUsesMatcher()

    lateinit var root: FunctionEmitter
    override lateinit var values: ValueEmitter
    override lateinit var calls: CallEmitter
    override lateinit var operators: OperatorEmitter
    override lateinit var matches: MatchEmitter
    override lateinit var guards: TypeGuardEmitter

    override fun emitAtom(mv: LocalVariablesSorter, atom: Atom, exit: Label?, doReturn: Boolean, needBoxing: Boolean) =
        root.emitAtom(mv, atom, exit, doReturn, needBoxing)

    /**
     * A function needs its `Matcher` frame iff its body reads or writes the binding stack.
     * Conservative — any doubt returns true (keep the frame). It touches the Matcher when:
     *  - it is multivalued (composes via `map?`/`flat-map?` → per-branch push/pop + BoundAtom);
     *  - it has an `Atom`-typed parameter (resolved via `Matcher.resolveBinding` in dispatch);
     *  - its body contains a `Match` (destructuring dispatch → resolveBinding / non-reduction
     *    fallback), a `match` space query, a multivalued call, or a lambda.
     * Lambdas (non-FunctionDefinition) always keep their frame — they run inside `simpleMap`/
     * `simpleFlatMap`, whose per-branch bindings we must not disturb.
     */
    private fun computeUsesMatcher(): Boolean {
        val fn = function as? FunctionDefinition ?: return true
        if (fn.isMultivalued()) return true
        if (fn.params.any { it.type == GroundedType.ATOM }) return true
        return bodyTouchesMatcher(fn.body)
    }

    private fun bodyTouchesMatcher(atom: Atom): Boolean = atom.anyInExpressions {
        it is Match || it is Lambda ||
            it is Expression && it.atoms.isNotEmpty() && (it.headName() == "match" || it.resolved?.isMultiValued == true)
    }
}
