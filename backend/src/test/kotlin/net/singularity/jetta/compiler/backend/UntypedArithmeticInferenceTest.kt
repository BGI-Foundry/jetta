package net.singularity.jetta.compiler.backend

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

/**
 * Type inference for arithmetic (and comparison) operands on UNTYPED functions.
 *
 * A function written without a `(: f (-> …))` signature used to leave its
 * parameters and its return position at the dynamic top `Atom`, so codegen emitted
 * an `ireturn`/`iadd` of a primitive against an `Object` descriptor → VerifyError.
 * Now:
 *  - arithmetic operands (`(+ $x $x)`) and comparison operands (`(== $m 0)`) pin an
 *    untyped variable to a numeric type, which [refineFunctionArrowTypes] lifts onto
 *    the parameter;
 *  - the return type is refined from the resolved body, treating a bare
 *    self-recursive call as carrying no information (a least-fixpoint from bottom)
 *    so tail-recursive bodies like gcd don't collapse to `Any`.
 *
 * A parameter's kind is what its callers pass (each test calls its function once);
 * one no static call reaches is a `Number`.
 *
 * `getMethod(name, Long::class.java)` throws unless the parameter is a primitive
 * `int`, so it doubles as an assertion that inference produced primitive slots.
 */
class UntypedArithmeticInferenceTest : EmitterTestBase() {
    private fun String.d() = replace('_', '$')

    @Test
    fun `arithmetic-only parameter is inferred Long`() {
        // (double $x) = (+ $x $x): $x is untyped but used only in arithmetic.
        compile("Double.metta", "(= (double _x) (+ _x _x))\n!(double 21)".d()).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("double", Long::class.java)
            assertEquals(java.lang.Long.TYPE, m.returnType, "return must be primitive long")
            assertEquals(42L, m.invoke(null, 21L))
        }
    }

    @Test
    fun `untyped self-recursive fib infers Long param and Long return`() {
        val fib = "(= (fib _n) (if (< _n 2) _n (+ (fib (- _n 1)) (fib (- _n 2)))))\n!(fib 10)".d()
        compile("UFib.metta", fib).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("fib", Long::class.java)
            assertEquals(java.lang.Long.TYPE, m.returnType, "return must be primitive long")
            assertEquals(55L, m.invoke(null, 10L))
            assertEquals(0L, m.invoke(null, 0L))
        }
    }

    @Test
    fun `untyped factorial infers Long`() {
        val fact = "(= (fact _n) (if (== _n 0) 1 (* _n (fact (- _n 1)))))\n!(fact 5)".d()
        compile("UFact.metta", fact).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("fact", Long::class.java)
            assertEquals(120L, m.invoke(null, 5L))
        }
    }

    @Test
    fun `untyped gcd with a bare recursive branch infers Long return`() {
        // The else branch is a bare `(gcd …)` recursive call; without least-fixpoint
        // return inference the `if` unifies Int (base case) with the call's provisional
        // Atom and the return type collapses to Any → VerifyError.
        val gcd = "(= (gcd _a _b) (if (== _b 0) _a (gcd _b (mod _a _b))))\n!(gcd 48 36)".d()
        compile("UGcd.metta", gcd).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("gcd", Long::class.java, Long::class.java)
            assertEquals(java.lang.Long.TYPE, m.returnType, "return must be primitive long")
            assertEquals(12L, m.invoke(null, 48L, 36L))
        }
    }

    @Test
    fun `untyped ackermann infers both params via comparison and arithmetic`() {
        // $n is pinned by (+ $n 1); $m's only non-recursive use is the comparison
        // (== $m 0) — the resolve-pass comparison symmetry is what types it Int.
        val ack = """
            (= (ack _m _n)
               (if (== _m 0) (+ _n 1)
                   (if (== _n 0) (ack (- _m 1) 1)
                       (ack (- _m 1) (ack _m (- _n 1))))))
            !(ack 2 3)
        """.trimIndent().d()
        compile("UAck.metta", ack).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("ack", Long::class.java, Long::class.java)
            assertEquals(java.lang.Long.TYPE, m.returnType, "return must be primitive long")
            assertEquals(9L, m.invoke(null, 2L, 3L))
            assertEquals(125L, m.invoke(null, 3L, 4L))
        }
    }

    @Test
    fun `float literal makes an untyped operand Double`() {
        // 1.5 forces float contagion: $x and the result are Double, not Int.
        compile("UAddD.metta", "(= (addd _x) (+ _x 1.5))\n!(addd 2.5)".d()).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("addd", Double::class.java)
            assertEquals(Double::class.javaPrimitiveType, m.returnType, "return must be primitive double")
            assertEquals(4.0, m.invoke(null, 2.5))
        }
    }

    /** The body says only "a number"; `(inc 1.5)` was truncated through a Long slot. */
    @Test
    fun `a parameter takes the kind its callers pass`() {
        compile("UInc.metta", "(= (inc _x) (+ _x 1))\n!(inc 1.5)".d()).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            assertEquals(3.5, result[0].getClass().getMethod("inc", Double::class.java).invoke(null, 2.5))
        }
    }

    @Test
    fun `callers of two kinds make the parameter a Number`() {
        compile("UInc2.metta", "(= (inc _x) (+ _x 1))\n!(inc 1)\n!(inc 1.5)".d()).let { (result, mc) ->
            assertTrue(mc.list().isEmpty(), "no diagnostics expected: ${mc.list()}")
            val m = result[0].getClass().getMethod("inc", Any::class.java)
            assertEquals(2L, m.invoke(null, 1L))
            assertEquals(2.5, m.invoke(null, 1.5))
        }
    }

    /** No static call, or a name that escapes into data, leaves the callers unknown. */
    @Test
    fun `a function no static call reaches takes Number`() {
        compile("UNoCall.metta", "(= (inc _x) (+ _x 1))".d()).let { (result, _) ->
            result[0].getClass().getMethod("inc", Any::class.java)
        }
        compile("UEscape.metta", "(= (inc _x) (+ _x 1))\n(op inc)\n!(inc 1)".d()).let { (result, _) ->
            result[0].getClass().getMethod("inc", Any::class.java)
        }
    }
}
