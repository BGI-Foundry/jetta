package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import java.io.ByteArrayOutputStream
import java.io.PrintStream
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * A function made multivalued by what it calls, recursing on itself or printed by its caller.
 * Each answer is the reference's (`metta-repl`), up to the order of the bag. Each failed to
 * load (VerifyError) or crashed (ClassCastException) before.
 */
class MultivaluedRecursionTest : EmitterTestBase() {

    /** Compiles and runs [code], returning what it printed. */
    private fun run(name: String, code: String): String {
        val (result, messageCollector) = compile("$name.metta", code, mapImpl, flatMapImpl) { registerExternals(it) }
        messageCollector.list().forEach(::println)
        assertTrue(messageCollector.list().isEmpty())
        val classes = result.toMap().toClasses()
        JettaProgram.init(name)
        val out = ByteArrayOutputStream()
        val saved = System.out
        System.setOut(PrintStream(out, true))
        try {
            classes[name]!!.getMethod("__main").invoke(null)
        } finally {
            System.setOut(saved)
        }
        return out.toString().trim()
    }

    /** `(loop …)` in its own body returns the List of a lift's lambda, not a boxed int. */
    @Test
    fun `a function recursing through a multivalued call answers every branch`() {
        run(
            "RecursionThroughSuperpose",
            $$"""
                (= (pick) (superpose (1 2)))
                (= (loop $n $acc) (if (== $n 0) $acc (loop (- $n 1) (+ $acc (pick)))))
                !(assertEqualToResult (loop 2 0) (2 3 3 4))
            """.trimIndent()
        )
    }

    /** A bag mixes raw elements (`$acc` from `seq`) with atoms (`superpose`'s `Grounded`). */
    @Test
    fun `an Int bag of raw and atom elements is printed element by element`() {
        val printed = run(
            "PrintedIntBag",
            $$"""
                (= (f $n) (if (== $n 0) (superpose (1 2)) (+ 1 (f (- $n 1)))))
                !(println! (f 1))
            """.trimIndent()
        )
        assertEquals(listOf("2", "3"), printed.lines().sorted())
    }

    /** `next`'s held `Expression` parameter is forced to a bag, which makes `loop` multivalued. */
    @Test
    fun `recursion through a held Expression parameter`() {
        val printed = run(
            "RecursionThroughHeldParam",
            $$"""
                (: next (-> Expression Number))
                (= (next $e) (+ $e 1))
                (= (loop $n $acc) (if (== $n 0) $acc (loop (- $n 1) (next (+ $acc 0)))))
                !(println! (loop 3 0))
            """.trimIndent()
        )
        assertEquals("3", printed)
    }

    /** At another arity than it declares, a multivalued name is data, not a bag to lift (metta-repl). */
    @Test
    fun `a multivalued name applied at another arity is data`() {
        val printed = run(
            "MultivaluedAtOtherArity",
            $$"""
                (= (two $x) (superpose ($x 5)))
                (= (wrap $a) (W $a))
                !(println! (collapse (wrap (two 1 2))))
                !(println! (collapse (wrap (two 1))))
            """.trimIndent()
        )
        assertEquals(listOf("((W (two 1 2)))", "((W 1) (W 5))"), printed.lines())
    }
}
