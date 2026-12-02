package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.runtime.functions.JettaFunction

// Materialise a branch result and foliate its bindings onto it — see [Matcher.foliate].
private fun materialize(value: Any?): Any? = Matcher.foliate(value)

@Suppress("unused")
fun simpleMap(f: JettaFunction, list: List<Any?>): List<Any?> {
    val result = ArrayList<Any?>(list.size)
    for (element in list) {
        Matcher.push()
        val unwrapped = if (element is BoundAtom) {
            Matcher.installBindings(element.bindings)
            element.atom
        } else element
        result.add(materialize(f.apply(arrayOf(unwrapped))))
        Matcher.pop()
    }
    return result
}

@Suppress("unused")
fun simpleFlatMap(f: JettaFunction, list: List<Any?>): List<Any?> {
    val result = ArrayList<Any?>(list.size)
    for (element in list) {
        Matcher.push()
        val unwrapped = if (element is BoundAtom) {
            Matcher.installBindings(element.bindings)
            element.atom
        } else element
        // null (no applicable clause) is an empty branch and contributes nothing. A branch whose
        // shape is only known at run time may return a bag or a scalar; a scalar is a singleton bag.
        when (val branch = f.apply(arrayOf(unwrapped))) {
            null -> {}
            is List<*> -> branch.forEach { result.add(materialize(it)) }
            else -> result.add(materialize(branch))
        }
        Matcher.pop()
    }
    return result
}
