package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Grounded
import java.lang.invoke.MethodHandle
import java.lang.invoke.MethodHandles
import java.lang.invoke.MethodType
import java.lang.invoke.SwitchPoint
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.readText

/**
 * A `name → compiled-method` linker table for variable-head dispatch in a compiled program.
 * Loaded by `JettaProgram.init` from the first four columns of `<program>.jctx` (the remaining
 * columns serve the compiler), it lets [JettaCallSite.dispatch] resolve `($f x)`, with `$f` naming
 * a user function, by linking against that function's compiled method. Grounded operators are
 * seeded too ([GroundedOps]).
 *
 * Each entry holds a [MethodHandle] plus the declared JVM parameter/return types, from which
 * [Entry.boxed] adapts it to call-site values: boxed `Atom`/`Grounded` arguments in, an atom out.
 */
object JettaLinkRegistry {

    /** One resolved link: the compiled method and the types needed to bridge args/return. */
    class Entry(
        val handle: MethodHandle,
        val paramTypes: Array<Class<*>>,
        val returnType: Class<*>,
        val multivalued: Boolean,
        /** A grounded operator (`+`/`-`/…): a null result means "not computable" — leave inert. */
        val groundedOp: Boolean = false,
        /** The module that defines it (the `.jctx` owner column); null for a grounded operator. */
        val owner: String? = null,
    ) {
        /** The method as `(Object[])Object` over call-site values; see [boxedHandle]. */
        val boxed: MethodHandle by lazy { boxedHandle(handle, paramTypes, multivalued) }
    }

    private val table = HashMap<String, Entry>()

    /**
     * Invalidated whenever the table is cleared, so a call site that cached an [Entry]
     * ([DispatchSite]) drops it when another program is loaded.
     */
    @Volatile
    var epoch = SwitchPoint()
        private set

    /** Clear the table. Called by [JettaProgram.init] before (re)loading a program. */
    fun reset() {
        table.clear()
        SwitchPoint.invalidateAll(arrayOf(epoch))
        epoch = SwitchPoint()
    }

    fun lookup(name: String): Entry? = table[name]

    /**
     * Load `<programName>.jctx` from [dataDir] and resolve every entry against [loader].
     * Missing file → no-op (a program with no linkable functions, or run without artifacts).
     * A single entry that fails to resolve (class not on the classpath, method absent) is
     * skipped rather than aborting the whole load; that application falls back to rule reduction.
     */
    fun load(dataDir: Path, programName: String, loader: ClassLoader) {
        reset()
        seedGroundedOps()
        val file = dataDir.resolve("$programName.jctx")
        if (!file.exists()) return
        val lookup = MethodHandles.publicLookup()
        file.readText().lineSequence().forEach { line ->
            if (line.isBlank()) return@forEach
            val parts = line.split('\t')
            // At least the four linking columns; later columns carry the compile-time interface and
            // are ignored, so the artifact can grow without breaking an older runtime.
            if (parts.size < 4) return@forEach
            val (name, owner, descriptor, multivalued) = parts
            try {
                val ownerClass = Class.forName(owner.replace('/', '.'), false, loader)
                val mt = MethodType.fromMethodDescriptorString(descriptor, loader)
                val handle = lookup.findStatic(ownerClass, name, mt)
                table[name] = Entry(handle, mt.parameterArray(), mt.returnType(), multivalued.toBoolean(), owner = owner)
            } catch (_: ReflectiveOperationException) {
                // Unresolvable link — leave it out; dispatch falls back to rule reduction.
            }
        }
    }

    /**
     * Register the grounded operators (`+`/`-`/`*`/…) as MethodHandles keyed by their operator
     * symbol, so variable-head dispatch resolves and invokes them through the same MethodHandle
     * path as user functions (see [GroundedOps]). Always available in a compiled run, whether or
     * not the program has a `.jctx`.
     */
    private fun seedGroundedOps() {
        val lookup = MethodHandles.publicLookup()
        val mt = MethodType.methodType(Atom::class.java, Any::class.java, Any::class.java)
        val params = arrayOf<Class<*>>(Any::class.java, Any::class.java)
        GroundedOps.OPS.forEach { (op, method) ->
            val handle = lookup.findStatic(GroundedOps::class.java, method, mt)
            table[op] = Entry(handle, params, Atom::class.java, multivalued = false, groundedOp = true)
        }
        val unary = MethodType.methodType(Atom::class.java, Any::class.java)
        GroundedOps.UNARY_OPS.forEach { (op, method) ->
            val handle = lookup.findStatic(GroundedOps::class.java, method, unary)
            table[op] = Entry(handle, arrayOf(Any::class.java), Atom::class.java, multivalued = false, groundedOp = true)
        }
    }

    /**
     * Invoke the linked method for [entry] with JeTTa call-site [args] (boxed `Atom`s /
     * `Grounded` wrappers): the [Entry.boxed] view, a `List` bag for a multivalued method.
     */
    fun invoke(entry: Entry, args: Array<Any?>): Any? = entry.boxed.invoke(args)

    /**
     * [handle] adapted to call-site values: each argument is bridged to its declared parameter
     * type ([asInt] … [asAtom]), the arguments arrive as one `Object[]`, and a single-valued result
     * is boxed as an atom ([boxResult]). Built once per entry, so the JIT sees one constant handle.
     */
    private fun boxedHandle(handle: MethodHandle, paramTypes: Array<Class<*>>, multivalued: Boolean): MethodHandle {
        val filters = Array(paramTypes.size) { i ->
            val target = paramTypes[i]
            BRIDGES[target.kotlin.javaPrimitiveType ?: target]?.asType(MethodType.methodType(target, Any::class.java))
                ?: BRIDGE_ATOM.asType(MethodType.methodType(target, Any::class.java))
        }
        val bridged = MethodHandles.filterArguments(handle.asFixedArity(), 0, *filters)
        val generic = bridged.asType(bridged.type().changeReturnType(Any::class.java))
        val result = if (multivalued) generic else MethodHandles.filterReturnValue(generic, BOX_RESULT)
        return result.asSpreader(Array<Any?>::class.java, paramTypes.size)
    }

    // Bridges from a call-site value to a parameter. A primitive or `String` parameter takes the raw
    // value under the `BoundAtom`/`Grounded` envelope; any other parameter takes the atom form.
    @JvmStatic private fun asInt(value: Any?): Int = (unwrap(value) as Number).toInt()
    @JvmStatic private fun asLong(value: Any?): Long = (unwrap(value) as Number).toLong()
    @JvmStatic private fun asDouble(value: Any?): Double = (unwrap(value) as Number).toDouble()
    @JvmStatic private fun asBoolean(value: Any?): Boolean = unwrap(value) as Boolean
    @JvmStatic private fun asString(value: Any?): String = unwrap(value) as String
    @JvmStatic private fun asAtom(value: Any?): Any? = when (value) {
        is BoundAtom -> value.atom
        is Atom -> value
        null -> null
        else -> Grounded(value)
    }

    /** A single-valued result composes as data: a primitive or `String` is boxed in `Grounded`. */
    @JvmStatic private fun boxResult(result: Any?): Any? = when (result) {
        is Atom, null -> result
        else -> Grounded(result)
    }

    /** Strip `BoundAtom`/`Grounded` envelopes down to the raw underlying value. */
    private fun unwrap(value: Any?): Any? = when (value) {
        is BoundAtom -> unwrap(value.atom)
        is Grounded<*> -> value.value
        else -> value
    }

    private val SELF = MethodHandles.lookup()
    private fun bridge(name: String, type: Class<*>): MethodHandle =
        SELF.findStatic(JettaLinkRegistry::class.java, name, MethodType.methodType(type, Any::class.java))

    private val BRIDGES: Map<Class<*>, MethodHandle> = mapOf(
        Int::class.javaPrimitiveType!! to bridge("asInt", Int::class.javaPrimitiveType!!),
        Long::class.javaPrimitiveType!! to bridge("asLong", Long::class.javaPrimitiveType!!),
        Double::class.javaPrimitiveType!! to bridge("asDouble", Double::class.javaPrimitiveType!!),
        Boolean::class.javaPrimitiveType!! to bridge("asBoolean", Boolean::class.javaPrimitiveType!!),
        String::class.java to bridge("asString", String::class.java),
    )
    private val BRIDGE_ATOM = bridge("asAtom", Any::class.java)
    private val BOX_RESULT = bridge("boxResult", Any::class.java)
}
