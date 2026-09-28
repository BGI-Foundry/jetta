package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.toJvmType
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * A grounded VALUE type — one compiled as a raw JVM primitive or bare String, not as an
 * [net.singularity.jetta.compiler.frontend.ir.Atom] reference. Such a value must be boxed
 * and wrapped in a `Grounded` to live inside quoted/Atom-typed data.
 */
/** A type whose parameter slot physically holds a JVM primitive, so `ALOAD` cannot read it. */
private fun GroundedType.isPrimitiveSlot(): Boolean = when (this) {
    GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE, GroundedType.BOOLEAN -> true
    else -> false
}

/** The top reference types any Atom fits into — where a primitive has to be wrapped to fit. */
private fun Atom?.isBroadRef(): Boolean = this == GroundedType.ATOM || this == GroundedType.ANY

/**
 * Load a primitive parameter slot and leave it on the stack as an `Atom`: box it, then wrap the
 * box in a `Grounded`. `NEW`/`DUP` come first so the boxed value lands in argument position with
 * no temporary local. The trailing `null, 2, null` are the synthetic default-argument constructor's
 * position, mask and marker — the same shape `FunctionEmitter.wrapValueOnStackInGrounded` emits.
 */
private fun loadPrimitiveSlotAsGrounded(mv: MethodVisitor, type: GroundedType, slot: Int) {
    val (loadOpcode, boxOwner, boxDescriptor) = when (type) {
        GroundedType.INT -> Triple(Opcodes.ILOAD, "java/lang/Integer", "(I)Ljava/lang/Integer;")
        GroundedType.BOOLEAN -> Triple(Opcodes.ILOAD, "java/lang/Boolean", "(Z)Ljava/lang/Boolean;")
        GroundedType.LONG -> Triple(Opcodes.LLOAD, "java/lang/Long", "(J)Ljava/lang/Long;")
        GroundedType.DOUBLE -> Triple(Opcodes.DLOAD, "java/lang/Double", "(D)Ljava/lang/Double;")
        else -> throw IllegalArgumentException("not a primitive slot: $type")
    }
    val grounded = "net/singularity/jetta/compiler/frontend/ir/Grounded"
    mv.visitTypeInsn(Opcodes.NEW, grounded)
    mv.visitInsn(Opcodes.DUP)
    mv.visitVarInsn(loadOpcode, slot)
    mv.visitMethodInsn(Opcodes.INVOKESTATIC, boxOwner, "valueOf", boxDescriptor, false)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitInsn(Opcodes.ICONST_2)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitMethodInsn(
        Opcodes.INVOKESPECIAL,
        grounded,
        "<init>",
        "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;" +
            "ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        false
    )
}

fun GroundedType.isGroundedValue(): Boolean = when (this) {
    GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE,
    GroundedType.BOOLEAN, GroundedType.STRING -> true
    else -> false
}

fun FunctionLike.getParameterIndex(variable: Variable): Int = params.getParameterIndex(variable)

fun List<Variable>.getParameterIndex(variable: Variable): Int {
    var jvmIndex = 0
    forEach {
        if (it.name == variable.name) return jvmIndex
        // 64-bit primitives (long, double) consume two JVM local slots; everything
        // else (int / boolean / object refs of any flavour) takes one.
        when (it.type) {
            GroundedType.LONG,
            GroundedType.DOUBLE -> jvmIndex += 2

            GroundedType.INT,
            GroundedType.BOOLEAN,
            GroundedType.STRING,
            GroundedType.ANY,
            GroundedType.NOTHING,
            GroundedType.SPACE,
            GroundedType.LIST,
            GroundedType.ATOM,
            GroundedType.EXPRESSION,
            is ArrowType,
            is SeqType -> jvmIndex++

            else -> TODO("type=" + it.type + " (" + it + ")")
        }
    }
    return -1
}

fun emitLoadVar(
    mv: MethodVisitor,
    variable: Variable,
    params: List<Variable>,
    isStatic: Boolean,
    className: String?
) {
    fun emitField() {
        mv.visitVarInsn(Opcodes.ALOAD, 0)
        mv.visitFieldInsn(
            Opcodes.GETFIELD,
            className ?: throw IllegalArgumentException(variable.toString()),
            variable.name,
            variable.type!!.toJvmType()
        )
    }

    val offset = if (isStatic) 0 else 1
    val index = params.getParameterIndex(variable)

    // Variable not found in params and no class to load field from —
    // this is a match-time variable (e.g., nested pattern variable).
    // Generate a runtime Variable object so it can be resolved by the matcher.
    if (index < 0 && className == null) {
        emitNewVariable(mv, variable.name)
        return
    }

    // The physical slot holds the param's DECLARED type; the usage type (`variable.type`)
    // can differ — e.g. an Atom-typed param passed where a callee expects a primitive
    // (`(solve $s:Atom $d:Atom)` calling `(gen $d:Int)`). Keying the load purely on the
    // usage type would emit ILOAD over an Atom slot -> VerifyError. When the slot is a
    // boxed/Atom reference but a numeric/boolean primitive is wanted, ALOAD the reference
    // and unwrap+unbox it instead.
    val slotType = if (index >= 0) params.firstOrNull { it.name == variable.name }?.type else null
    val usage = variable.type
    val slotIsBroadRef = slotType == GroundedType.ATOM || slotType == GroundedType.ANY
    if (index >= 0 && slotIsBroadRef &&
        (usage == GroundedType.INT || usage == GroundedType.LONG ||
            usage == GroundedType.DOUBLE || usage == GroundedType.BOOLEAN)
    ) {
        mv.visitVarInsn(Opcodes.ALOAD, index + offset)
        unwrapGroundedToPrimitive(mv, usage as GroundedType)
        return
    }
    // Same slot-vs-usage reconciliation, reference side: the slot holds the broad top `Atom`/
    // `Any`, but this use site was resolved to the narrower `Expression` subtype (e.g. `$tail`
    // bound from `cdr-atom : (-> Atom Atom)` then passed to a `(-> Expression …)` parameter).
    // A bare ALOAD leaves an `Atom`, which the verifier rejects where `Expression` is required
    // (Atom is a supertype, not a subtype) — downcast to the usage type.
    if (index >= 0 && slotIsBroadRef && usage == GroundedType.EXPRESSION) {
        mv.visitVarInsn(Opcodes.ALOAD, index + offset)
        mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
        return
    }
    // The reconciliation the other way round: the slot holds a PRIMITIVE and this use site wants
    // the broad `Atom`/`Any` reference. A `let`-bound number referenced inside data is the case —
    // `(let $a (+ $n 1) (let $x (superpose ($a $a)) $x))`, where the lift makes the outer `let` a
    // lambda whose parameter is `Int` while the `$a`s inside the tuple resolved to `Atom`. ALOAD
    // over an int slot is not a wrong value, it is an unverifiable method ("Bad local variable
    // type"), so nothing downstream gets a chance to fix it up. Load the primitive and present it
    // as the Atom the use site asked for: box, then wrap in `Grounded`.
    //
    // A `String` slot is deliberately not included: it is already a reference, so the load itself
    // verifies, and wrapping it here would change how existing string paths reach Atom positions.
    if (index >= 0 && usage.isBroadRef() && slotType is GroundedType && slotType.isPrimitiveSlot()) {
        loadPrimitiveSlotAsGrounded(mv, slotType, index + offset)
        return
    }

    when (variable.type) {
        GroundedType.INT,
        GroundedType.BOOLEAN -> {
            if (index < 0)
                emitField()
            else
                mv.visitVarInsn(Opcodes.ILOAD, index + offset)
        }

        GroundedType.LONG -> {
            if (index < 0)
                emitField()
            else
                mv.visitVarInsn(Opcodes.LLOAD, index + offset)
        }

        GroundedType.DOUBLE -> {
            if (index < 0)
                emitField()
            else
                mv.visitVarInsn(Opcodes.DLOAD, index + offset)
        }

        GroundedType.STRING,
        GroundedType.ANY,
        GroundedType.NOTHING,
        GroundedType.SPACE,
        GroundedType.LIST,
        GroundedType.ATOM,
        GroundedType.EXPRESSION,
        is ArrowType,
        is SeqType -> {
            if (index < 0)
                emitField()
            else
                mv.visitVarInsn(Opcodes.ALOAD, index + offset)
        }

        else -> TODO("Not implemented yet " + variable + " (" + variable.type + ")")
    }
}

/**
 * Given a `Grounded` [net.singularity.jetta.compiler.frontend.ir.Atom] on the stack,
 * unwrap it to the raw boxed value (`Grounded.getValue()`) and unbox to [type]'s JVM
 * primitive. Used when a value that is an Atom at runtime — a destructured pattern
 * variable, or the result of a multivalued/structural-dispatch call — must be consumed
 * as a primitive (arithmetic, comparison, primitive return).
 */
fun unwrapGroundedToPrimitive(mv: MethodVisitor, type: GroundedType) {
    mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Grounded")
    mv.visitMethodInsn(
        Opcodes.INVOKEVIRTUAL,
        "net/singularity/jetta/compiler/frontend/ir/Grounded",
        "getValue",
        "()Ljava/lang/Object;",
        false
    )
    unboxIfNeeded(mv, type)
}

/**
 * Read an `Object`-typed reference as a primitive [type], accepting either envelope: a `Grounded`
 * wrapping the value, or the bare box a call site produced from a computed primitive. That is the
 * `Any` calling convention — `(: r (-> Any Any))` / `(: r (-> Number Number))` — where
 * `(r (+ 1 2))` boxes an `Integer` into the slot while a value arriving as data is `Grounded`.
 * [unwrapGroundedToPrimitive] stays the path for `Atom`-typed slots, which hold Atoms by
 * construction; keeping the two apart leaves that (hot) path byte-identical.
 */
fun unwrapReferenceToPrimitive(mv: MethodVisitor, type: GroundedType) {
    mv.visitMethodInsn(
        Opcodes.INVOKESTATIC,
        "net/singularity/jetta/runtime/Convert",
        "unwrapValue",
        "(Ljava/lang/Object;)Ljava/lang/Object;",
        false
    )
    unboxIfNeeded(mv, type)
}

fun unboxIfNeeded(mv: MethodVisitor, type: GroundedType?) {
    when (type) {
        GroundedType.INT -> {
            mv.visitTypeInsn(Opcodes.CHECKCAST, "java/lang/Number")
            mv.visitMethodInsn(
                Opcodes.INVOKEVIRTUAL,
                "java/lang/Number",
                "intValue",
                "()I",
                false
            )
        }

        GroundedType.LONG -> {
            mv.visitTypeInsn(Opcodes.CHECKCAST, "java/lang/Number")
            mv.visitMethodInsn(
                Opcodes.INVOKEVIRTUAL,
                "java/lang/Number",
                "longValue",
                "()J",
                false
            )
        }

        GroundedType.DOUBLE -> {
            mv.visitTypeInsn(Opcodes.CHECKCAST, "java/lang/Number")
            mv.visitMethodInsn(
                Opcodes.INVOKEVIRTUAL,
                "java/lang/Number",
                "doubleValue",
                "()D",
                false
            )
        }

        GroundedType.BOOLEAN -> {
            mv.visitTypeInsn(Opcodes.CHECKCAST, "java/lang/Boolean")
            mv.visitMethodInsn(
                Opcodes.INVOKEVIRTUAL,
                "java/lang/Boolean",
                "booleanValue",
                "()Z",
                false
            )
        }

        // Reference types — already objects, no unbox needed.
        GroundedType.STRING,
        GroundedType.ANY,
        GroundedType.NOTHING,
        GroundedType.SPACE,
        GroundedType.LIST,
        GroundedType.ATOM,
        GroundedType.EXPRESSION,
        null -> {
        }

        else -> TODO("Not implemented yet $type")
    }
}

fun boxIfNeeded(mv: MethodVisitor, type: GroundedType?) {
    when (type) {
        GroundedType.INT -> mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/lang/Integer",
            "valueOf",
            "(I)Ljava/lang/Integer;",
            false
        )

        GroundedType.LONG -> mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/lang/Long",
            "valueOf",
            "(J)Ljava/lang/Long;",
            false
        )

        GroundedType.DOUBLE -> mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/lang/Double",
            "valueOf",
            "(D)Ljava/lang/Double;",
            false
        )

        GroundedType.BOOLEAN -> mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/lang/Boolean",
            "valueOf",
            "(Z)Ljava/lang/Boolean;",
            false
        )

        GroundedType.STRING,
        GroundedType.ANY,
        GroundedType.NOTHING,
        GroundedType.SPACE,
        GroundedType.LIST,
        GroundedType.ATOM,
        GroundedType.EXPRESSION,
        null -> {
        }

        else -> TODO("Not implemented yet $type")
    }
}

fun Lambda.capturedVariables(): List<Variable> {
    val result = mutableListOf<Variable>()
    val seen = mutableSetOf<String>()
    fun collect(params: List<Variable>, atom: Atom) {
        when (atom) {
            is Variable -> {
                val found = params.find { it.name == atom.name }
                if (found == null && seen.add(atom.name)) result.add(atom)
            }

            is Expression -> {
                atom.atoms.forEach {
                    collect(params, it)
                }
            }

            // A nested lambda's OWN parameters are bound inside it, so they are not captures of
            // the enclosing one. Both shapes of body have to say so: the non-Expression case used
            // to pass `params` alone, which made `(\ ($b) $b)` — precisely what the innermost
            // `let` of a nested `let` collapses to — report `$b` as captured by the lambda around
            // it. The enclosing method then had a phantom leading capture parameter, and at the
            // creation site `emitLoadVar` could not find `$b` among its own parameters and
            // pushed the IR `Variable` object instead: "Type 'Variable' is not assignable to
            // integer" at the `invokedynamic`, at class load. Nested `let`/`chain` — how the whole
            // reference `stdlib.metta` is written — could not compile because of it.
            is Lambda -> collect(params + atom.params, atom.body)

            else -> {}
        }
    }
    when (val b = body) {
        is Expression -> b.atoms.forEach {
            collect(params, it)
        }

        else -> collect(params, body)
    }
    return result
}

fun emitLoadInt(mv: LocalVariablesSorter, value: Int) {
    when (value) {
        0 -> mv.visitInsn(Opcodes.ICONST_0)
        1 -> mv.visitInsn(Opcodes.ICONST_1)
        2 -> mv.visitInsn(Opcodes.ICONST_2)
        3 -> mv.visitInsn(Opcodes.ICONST_3)
        4 -> mv.visitInsn(Opcodes.ICONST_4)
        5 -> mv.visitInsn(Opcodes.ICONST_5)
        // BIPUSH/SIPUSH take a SIGNED byte/short operand, so they must only be used
        // within their range — else the operand wraps (144 → -112). Widen past them to
        // an LDC of the int constant. Covers negatives too (e.g. -1 → BIPUSH).
        in Byte.MIN_VALUE.toInt()..Byte.MAX_VALUE.toInt() -> mv.visitIntInsn(Opcodes.BIPUSH, value)
        in Short.MIN_VALUE.toInt()..Short.MAX_VALUE.toInt() -> mv.visitIntInsn(Opcodes.SIPUSH, value)
        else -> mv.visitLdcInsn(value)
    }
}

/**
 * Emits bytecode to create a new runtime [Variable].
 */
fun emitNewVariable(mv: MethodVisitor, name: String) {
    mv.visitTypeInsn(Opcodes.NEW, "net/singularity/jetta/compiler/frontend/ir/Variable")
    mv.visitInsn(Opcodes.DUP)
    mv.visitLdcInsn(name)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitIntInsn(Opcodes.BIPUSH, 6)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitMethodInsn(
        Opcodes.INVOKESPECIAL,
        "net/singularity/jetta/compiler/frontend/ir/Variable",
        "<init>",
        "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/Atom;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        false
    )
}