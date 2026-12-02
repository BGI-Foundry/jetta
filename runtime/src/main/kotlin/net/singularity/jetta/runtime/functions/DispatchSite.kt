package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import java.lang.invoke.MethodHandle
import java.lang.invoke.MethodHandles
import java.lang.invoke.MethodType
import java.lang.invoke.MutableCallSite

/**
 * An `invokedynamic` dispatch site with an inline cache: the run-time half of static linking.
 *
 * A site whose head turns out to name a linked function (`($f $x)` with `$f` = `inc`, `(+ …)` reached
 * as data) learns it: the head is tested by name and the function's handle is called straight from the
 * site, which the JIT can inline — what `INVOKESTATIC` would have been had the head been known at
 * compile time. Any other head, or a test that fails, takes [JettaCallSite.dispatch].
 *
 * Up to [MAX_HEADS] heads are cached per site; past that the site is megamorphic and calls `dispatch`
 * directly. Every cached head is guarded by [JettaLinkRegistry.epoch], so loading another program
 * resets the site. A grounded operator that answers null (operands it cannot compute) falls back to
 * `dispatch` too, which leaves the call inert. With [ResidualStats] on, nothing is cached, so every
 * call is counted.
 *
 * What is cached is exactly what `dispatch` would do first, and a cached entry stays right for the
 * program: the table is fixed between loads, and a module's visibility ([Evaluator.linkedEntry]) only
 * grows as `import!`s run.
 */
internal class DispatchSite(private val spaceName: String, type: MethodType) : MutableCallSite(type) {
    private val generic: MethodHandle = MethodHandles.insertArguments(DISPATCH, 0, spaceName).asType(type)
    private val miss: MethodHandle = MISS.bindTo(this).asType(type)
    private var epoch = JettaLinkRegistry.epoch
    private var heads = 0

    init {
        target = miss
    }

    @Suppress("unused") // the MISS handle
    fun miss(head: Any?, args: Array<Any?>): Any? {
        learn(head, args.size)
        return JettaCallSite.dispatch(spaceName, head, args)
    }

    private fun learn(head: Any?, arity: Int) {
        if (ResidualStats.enabled) return
        val name = when (head) {
            is Symbol -> head.name
            is Special -> head.value
            else -> return // a lambda, or a variable whose binding changes per call
        }
        val epoch = JettaLinkRegistry.epoch
        if (epoch !== this.epoch) {
            this.epoch = epoch
            heads = 0
            target = miss
        }
        val entry = Evaluator.linkedEntry(name, arity, builtins = false) ?: return
        if (heads == MAX_HEADS) {
            target = generic
            return
        }
        val call = MethodHandles.dropArguments(entry.boxed, 0, OBJECT).asType(type())
        val answer = if (entry.groundedOp) MethodHandles.foldArguments(orDispatch, call) else call
        val test = MethodHandles.dropArguments(MethodHandles.insertArguments(IS_HEAD, 0, name), 1, ARGS)
            .asType(type().changeReturnType(Boolean::class.javaPrimitiveType))
        val guarded = MethodHandles.guardWithTest(test, answer, target)
        target = epoch.guardWithTest(guarded, miss)
        heads++
    }

    /** `(result, head, args)`: a grounded operator's result, or `dispatch` when it answered null. */
    private val orDispatch: MethodHandle by lazy {
        MethodHandles.insertArguments(OR_DISPATCH, 0, spaceName)
            .asType(type().insertParameterTypes(0, Any::class.java))
    }

    companion object {
        private const val MAX_HEADS = 4

        @JvmStatic
        fun isHead(name: String, head: Any?): Boolean = when (head) {
            is Symbol -> head.name == name
            is Special -> head.value == name
            else -> false
        }

        @JvmStatic
        fun orDispatch(spaceName: String, result: Any?, head: Any?, args: Array<Any?>): Any? =
            result ?: JettaCallSite.dispatch(spaceName, head, args)

        private val LOOKUP = MethodHandles.lookup()
        private val OBJECT = Any::class.java
        private val ARGS = Array<Any?>::class.java
        private val DISPATCH = LOOKUP.findStatic(
            JettaCallSite::class.java, "dispatch",
            MethodType.methodType(OBJECT, String::class.java, OBJECT, ARGS),
        )
        private val MISS = LOOKUP.findVirtual(
            DispatchSite::class.java, "miss", MethodType.methodType(OBJECT, OBJECT, ARGS),
        )
        private val IS_HEAD = LOOKUP.findStatic(
            DispatchSite::class.java, "isHead",
            MethodType.methodType(Boolean::class.javaPrimitiveType, String::class.java, OBJECT),
        )
        private val OR_DISPATCH = LOOKUP.findStatic(
            DispatchSite::class.java, "orDispatch",
            MethodType.methodType(OBJECT, String::class.java, OBJECT, OBJECT, ARGS),
        )
    }
}
