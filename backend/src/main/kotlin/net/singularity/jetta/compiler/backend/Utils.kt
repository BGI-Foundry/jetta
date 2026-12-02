package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.toJvmType
import org.objectweb.asm.MethodVisitor
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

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
    emitNewGrounded(mv) {
        mv.visitVarInsn(loadOpcode, slot)
        mv.visitMethodInsn(Opcodes.INVOKESTATIC, boxOwner, "valueOf", boxDescriptor, false)
    }
}

/**
 * A grounded VALUE type — one compiled as a raw JVM primitive or bare String, not as an
 * [net.singularity.jetta.compiler.frontend.ir.Atom] reference. Such a value must be boxed
 * and wrapped in a `Grounded` to live inside quoted/Atom-typed data.
 */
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
            GroundedType.NUMBER,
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
) {
    val index = params.getParameterIndex(variable)

    // Not a parameter: a match-time variable (e.g. a nested pattern variable), emitted as a
    // runtime Variable object for the matcher to resolve.
    if (index < 0) {
        emitNewVariable(mv, variable.name)
        return
    }

    // The slot holds the param's DECLARED type; the usage type (`variable.type`) can differ,
    // e.g. an Atom-typed param passed where a callee expects an Int. A broad-reference slot
    // used as a primitive is loaded with ALOAD, then unwrapped and unboxed.
    val slotType = params.firstOrNull { it.name == variable.name }?.type
    val usage = variable.type
    // A number of unknown kind on one side only: load the slot as it is, then convert.
    if (slotType is GroundedType && usage is GroundedType && slotType != usage &&
        (slotType == GroundedType.NUMBER || usage == GroundedType.NUMBER)
    ) {
        mv.visitVarInsn(Type.getType(slotType.toJvmType()).getOpcode(Opcodes.ILOAD), index)
        emitNumberConversion(mv, slotType, usage)
        return
    }
    val slotIsBroadRef = slotType == GroundedType.ATOM || slotType == GroundedType.ANY
    if (slotIsBroadRef &&
        (usage == GroundedType.INT || usage == GroundedType.LONG ||
            usage == GroundedType.DOUBLE || usage == GroundedType.BOOLEAN)
    ) {
        mv.visitVarInsn(Opcodes.ALOAD, index)
        unwrapGroundedToPrimitive(mv, usage as GroundedType)
        return
    }
    // A broad `Atom`/`Any` slot used as the narrower `Expression` (e.g. a `cdr-atom` result
    // passed to an `Expression` parameter): downcast.
    if (slotIsBroadRef && usage == GroundedType.EXPRESSION) {
        mv.visitVarInsn(Opcodes.ALOAD, index)
        mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
        return
    }
    // A primitive slot used as a broad `Atom`/`Any` reference, e.g. the Int `$a` inside the data
    // of `(let $a (+ $n 1) (superpose ($a $a)))`: box and wrap in `Grounded`. A `String` slot is
    // excluded: it is already a reference, and string paths reach Atom positions on their own.
    if (usage.isBroadRef() && slotType is GroundedType && slotType.isPrimitiveSlot()) {
        loadPrimitiveSlotAsGrounded(mv, slotType, index)
        return
    }

    when (variable.type) {
        GroundedType.INT,
        GroundedType.BOOLEAN -> mv.visitVarInsn(Opcodes.ILOAD, index)

        GroundedType.LONG -> mv.visitVarInsn(Opcodes.LLOAD, index)

        GroundedType.DOUBLE -> mv.visitVarInsn(Opcodes.DLOAD, index)

        GroundedType.STRING,
        GroundedType.ANY,
        GroundedType.NUMBER,
        GroundedType.NOTHING,
        GroundedType.SPACE,
        GroundedType.LIST,
        GroundedType.ATOM,
        GroundedType.EXPRESSION,
        is ArrowType,
        is SeqType -> mv.visitVarInsn(Opcodes.ALOAD, index)

        else -> TODO("Not implemented yet " + variable + " (" + variable.type + ")")
    }
}

/**
 * Unwrap the `Grounded` atom on the stack (`Grounded.getValue()`) and unbox it to [type]'s
 * JVM primitive, for an Atom-valued result consumed as a primitive.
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
 * `Any` calling convention: `(r (+ 1 2))` boxes an `Integer` into the slot while a value
 * arriving as data is `Grounded`. `Atom`-typed slots, which always hold Atoms, use the cheaper
 * [unwrapGroundedToPrimitive].
 */
fun unwrapReferenceToPrimitive(mv: MethodVisitor, type: GroundedType) {
    mv.visitMethodInsn(
        Opcodes.INVOKESTATIC,
        RuntimeNames.CONVERT,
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
        GroundedType.NUMBER,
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

/** Boxes a JVM primitive of [type] on the stack with its wrapper's `valueOf`; a reference is left as is. */
fun boxJvmPrimitive(mv: MethodVisitor, type: Type) {
    val (owner, desc) = when (type.sort) {
        Type.INT -> "java/lang/Integer" to "(I)Ljava/lang/Integer;"
        Type.BOOLEAN -> "java/lang/Boolean" to "(Z)Ljava/lang/Boolean;"
        Type.DOUBLE -> "java/lang/Double" to "(D)Ljava/lang/Double;"
        Type.LONG -> "java/lang/Long" to "(J)Ljava/lang/Long;"
        Type.FLOAT -> "java/lang/Float" to "(F)Ljava/lang/Float;"
        Type.CHAR -> "java/lang/Character" to "(C)Ljava/lang/Character;"
        Type.SHORT -> "java/lang/Short" to "(S)Ljava/lang/Short;"
        Type.BYTE -> "java/lang/Byte" to "(B)Ljava/lang/Byte;"
        else -> return
    }
    mv.visitMethodInsn(Opcodes.INVOKESTATIC, owner, "valueOf", desc, false)
}

/** The JVM primitive a grounded value type compiles to, or null for a reference type. */
fun Atom?.primitiveJvmType(): Type? = when (this) {
    GroundedType.INT -> Type.INT_TYPE
    GroundedType.LONG -> Type.LONG_TYPE
    GroundedType.DOUBLE -> Type.DOUBLE_TYPE
    GroundedType.BOOLEAN -> Type.BOOLEAN_TYPE
    else -> null
}

/** Boxes a primitive of [type]; reference types are left as they are, any other type is a compiler bug. */
fun boxIfNeeded(mv: MethodVisitor, type: GroundedType?) {
    type.primitiveJvmType()?.let { return boxJvmPrimitive(mv, it) }
    when (type) {
        GroundedType.STRING,
        GroundedType.ANY,
        GroundedType.NUMBER,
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

            // A nested lambda's own parameters are bound inside it, not captured: in
            // `(\ ($b) $b)` nested in another lambda, `$b` is no capture of the outer one.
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

fun emitLoadInt(mv: MethodVisitor, value: Int) {
    when (value) {
        0 -> mv.visitInsn(Opcodes.ICONST_0)
        1 -> mv.visitInsn(Opcodes.ICONST_1)
        2 -> mv.visitInsn(Opcodes.ICONST_2)
        3 -> mv.visitInsn(Opcodes.ICONST_3)
        4 -> mv.visitInsn(Opcodes.ICONST_4)
        5 -> mv.visitInsn(Opcodes.ICONST_5)
        // BIPUSH/SIPUSH take a signed byte/short operand; anything wider needs LDC.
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
private const val NAME_ATOM_CTOR =
    "(Ljava/lang/String;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"
private const val GROUNDED_CTOR =
    "(Ljava/lang/Object;Lnet/singularity/jetta/compiler/frontend/ir/SourcePosition;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"

/**
 * Finishes `new Owner(value)` with the value on the stack, through Kotlin's synthetic
 * default-argument constructor: `position` defaults (mask 2, then the marker). Tied to the
 * frontend-api constructors — a change to their parameter lists must change this.
 */
private fun emitDefaultPositionCtor(mv: MethodVisitor, owner: String, descriptor: String) {
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitInsn(Opcodes.ICONST_2)
    mv.visitInsn(Opcodes.ACONST_NULL)
    mv.visitMethodInsn(Opcodes.INVOKESPECIAL, owner, "<init>", descriptor, false)
}

/** `new Symbol(name)` or `new Special(name)`, by [owner]. */
fun emitNewNameAtom(mv: MethodVisitor, owner: String, name: String) {
    mv.visitTypeInsn(Opcodes.NEW, owner)
    mv.visitInsn(Opcodes.DUP)
    mv.visitLdcInsn(name)
    emitDefaultPositionCtor(mv, owner, NAME_ATOM_CTOR)
}

/** `new Grounded(value)`, where [pushValue] pushes the value as a reference. */
inline fun emitNewGrounded(mv: MethodVisitor, pushValue: () -> Unit) {
    mv.visitTypeInsn(Opcodes.NEW, GROUNDED_INTERNAL_NAME)
    mv.visitInsn(Opcodes.DUP)
    pushValue()
    emitGroundedCtor(mv)
}

@PublishedApi
internal fun emitGroundedCtor(mv: MethodVisitor) = emitDefaultPositionCtor(mv, GROUNDED_INTERNAL_NAME, GROUNDED_CTOR)

const val GROUNDED_INTERNAL_NAME = "net/singularity/jetta/compiler/frontend/ir/Grounded"
const val SYMBOL_INTERNAL_NAME = "net/singularity/jetta/compiler/frontend/ir/Symbol"
const val SPECIAL_INTERNAL_NAME = "net/singularity/jetta/compiler/frontend/ir/Special"

/**
 * Convert a primitive number on the stack between the kinds Int, Long and Double: widening, or
 * Long to Int where a declared `Int` takes it (Java's narrowing, the interop vocabulary's
 * own). Answers false, doing nothing, unless both sides are distinct primitive numeric kinds;
 * Double never narrows to an integer.
 */
fun emitPrimitiveNumberConversion(mv: MethodVisitor, from: Atom?, to: Atom?): Boolean {
    val opcode = when (from) {
        GroundedType.INT -> when (to) {
            GroundedType.LONG -> Opcodes.I2L
            GroundedType.DOUBLE -> Opcodes.I2D
            else -> return false
        }
        GroundedType.LONG -> when (to) {
            GroundedType.INT -> Opcodes.L2I
            GroundedType.DOUBLE -> Opcodes.L2D
            else -> return false
        }
        else -> return false
    }
    mv.visitInsn(opcode)
    return true
}

/**
 * Convert the value on the stack to or from a number of unknown kind ([GroundedType.NUMBER], an
 * `Object` holding a raw `java.lang.Number` or an atom). A primitive is boxed into it; out of it,
 * a primitive is unwrapped and unboxed, an atom slot gets the atom form (a raw number wrapped in
 * `Grounded`). Answers false, doing nothing, when neither side is NUMBER.
 */
fun emitNumberConversion(mv: MethodVisitor, from: Atom?, to: Atom?): Boolean {
    if (from != GroundedType.NUMBER && to != GroundedType.NUMBER) return false
    if (from == to) return true
    if (to == GroundedType.NUMBER) {
        from.primitiveJvmType()?.let { boxJvmPrimitive(mv, it) }
        return true
    }
    when (to) {
        GroundedType.INT, GroundedType.LONG, GroundedType.DOUBLE, GroundedType.BOOLEAN ->
            unwrapReferenceToPrimitive(mv, to as GroundedType)
        GroundedType.ATOM, GroundedType.EXPRESSION -> {
            mv.visitMethodInsn(
                Opcodes.INVOKESTATIC, RuntimeNames.NUMBERS, "asAtom",
                "(Ljava/lang/Object;)Lnet/singularity/jetta/compiler/frontend/ir/Atom;", false
            )
            if (to == GroundedType.EXPRESSION) {
                mv.visitTypeInsn(Opcodes.CHECKCAST, "net/singularity/jetta/compiler/frontend/ir/Expression")
            }
        }
        else -> {} // another `Object` slot (Any, Nothing): the value fits as it is
    }
    return true
}
