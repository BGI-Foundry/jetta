package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import net.singularity.jetta.runtime.space.SpaceId
import net.singularity.jetta.runtime.space.SpaceRegistry
import java.nio.file.Files
import java.lang.invoke.MethodHandles
import java.lang.invoke.MethodType
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame
import kotlin.test.assertTrue

class JettaCallSiteTest {

    // An empty/unknown space name: Spaces.match auto-creates an empty space,
    // so no `(= …)` rule matches and dispatch returns the inert expression.
    private val emptySpace = "JettaCallSiteTest-empty"

    @Test
    fun dispatchesToJettaFunction() {
        val sentinel = Any()
        val callable = JettaFunction { args -> args[0] }
        val result = JettaCallSite.dispatch(emptySpace, callable, arrayOf<Any?>(sentinel))
        assertSame(sentinel, result)
    }

    @Test
    fun dispatchOnUncallableHeadBuildsInertExpression() {
        val head = Symbol("Cons")
        val a = Symbol("X")
        val b = Symbol("Nil")
        val result = JettaCallSite.dispatch(emptySpace, head, arrayOf<Any?>(a, b))
        assertTrue(result is Expression, "expected Expression, got $result")
        assertEquals(3, result.atoms.size)
        assertSame(head, result.atoms[0])
        assertSame(a, result.atoms[1])
        assertSame(b, result.atoms[2])
    }

    @Test
    fun dispatchWrapsPrimitiveHeadInGrounded() {
        // A numeric or string sitting in head position is not callable; the
        // dispatcher should still wrap and emit data rather than crash.
        val result = JettaCallSite.dispatch(emptySpace, 42, arrayOf<Any?>(Symbol("x")))
        assertTrue(result is Expression)
        assertTrue(result.atoms[0] is Grounded<*>)
        assertEquals(42, (result.atoms[0] as Grounded<*>).value)
    }

    @Test
    fun dispatchWrapsPrimitiveArgsInGrounded() {
        val head = Symbol("inc")
        val result = JettaCallSite.dispatch(emptySpace, head, arrayOf<Any?>(5))
        assertTrue(result is Expression)
        assertTrue(result.atoms[1] is Grounded<*>)
        assertEquals(5, (result.atoms[1] as Grounded<*>).value)
    }

    @Test
    fun groundedOperatorAnswersBeforeASpaceRule() {
        // Measured on the reference (tests/hyperon/h19): `(= (+ 1 1) 3)` leaves `(+ 1 1)` at 2, also
        // where a rule body produces the term, as `((adder 1) 1)` -> `(+ 1 1)` does.
        JettaLinkRegistry.load(Files.createTempDirectory("jcs"), "none", javaClass.classLoader)
        val space = "JettaCallSiteTest-grounded"
        val plus = Special(Predefined.PLUS)
        fun rule(lhs: Expression, rhs: Expression) =
            Expression(Special(Predefined.PATTERN), lhs, rhs)
        val onePlusOne = Expression(plus, Grounded(1), Grounded(1))
        SpaceRegistry.getOrCreate(SpaceId.FromModule(space)).apply {
            add(Expression(Special(Predefined.PATTERN), onePlusOne, Grounded(3)))
            add(rule(Expression(Expression(Symbol("adder"), Variable("k")), Variable("x")),
                Expression(plus, Variable("k"), Variable("x"))))
        }
        assertEquals(listOf(Grounded(2)), Evaluator.evaluate(space, onePlusOne))
        val adder1 = Expression(Symbol("adder"), Grounded(1))
        assertEquals(Grounded(2), JettaCallSite.dispatch(space, adder1, arrayOf<Any?>(1)))
    }

    @Test
    fun argumentsAreEvaluatedBeforeTheHeadsRules() {
        // Measured on the reference (tests/hyperon/h21): with `(= (g 1) 2)` and `(= (f2 2) two)`,
        // `(f2 (g 1))` is `two` — the argument reaches `2` before `f2`'s rules are asked.
        val space = "JettaCallSiteTest-order"
        fun rule(lhs: Expression, rhs: Atom) = Expression(Special(Predefined.PATTERN), lhs, rhs)
        SpaceRegistry.getOrCreate(SpaceId.FromModule(space)).apply {
            add(rule(Expression(Symbol("g"), Grounded(1)), Grounded(2)))
            add(rule(Expression(Symbol("f2"), Grounded(2)), Symbol("two")))
        }
        val call = Expression(Symbol("f2"), Expression(Symbol("g"), Grounded(1)))
        assertEquals(listOf<Atom>(Symbol("two")), Evaluator.evaluate(space, call))
    }

    @Test
    fun bootstrapSiteInvokesALambdaHead() {
        val lookup = MethodHandles.lookup()
        val invokedType = MethodType.methodType(
            Any::class.java,
            Any::class.java,
            Array<Any?>::class.java,
        )
        val cs = JettaCallSite.bootstrap(lookup, "apply", invokedType, emptySpace)
        val callable = JettaFunction { args -> (args[0] as Int) + (args[1] as Int) }
        val sum = cs.target.invokeWithArguments(callable, arrayOf<Any?>(3, 4))
        assertEquals(7, sum)
    }

    @Test
    fun bootstrapTargetHandlesDataConstruction() {
        val lookup = MethodHandles.lookup()
        val invokedType = MethodType.methodType(
            Any::class.java,
            Any::class.java,
            Array<Any?>::class.java,
        )
        val cs = JettaCallSite.bootstrap(lookup, "apply", invokedType, emptySpace)
        val head = Symbol("Just")
        val out = cs.target.invokeWithArguments(head, arrayOf<Any?>(Symbol("v")))
        assertTrue(out is Expression)
    }

    @Test
    fun aSiteLearnsALinkedHeadAndForgetsItWithTheProgram() {
        JettaLinkRegistry.load(Files.createTempDirectory("jcs"), "none", javaClass.classLoader)
        val type = MethodType.methodType(Any::class.java, Any::class.java, Array<Any?>::class.java)
        val cs = JettaCallSite.bootstrap(MethodHandles.lookup(), "apply", type, emptySpace)
        val site = cs.dynamicInvoker()
        val plus = Symbol(Predefined.PLUS)
        val initial = cs.target
        assertEquals(Grounded(3), site.invoke(plus, arrayOf<Any?>(1, 2)))
        val learned = cs.target
        assertTrue(learned !== initial, "the site caches `+`")
        assertEquals(Grounded(7), site.invoke(plus, arrayOf<Any?>(3, 4)))
        // Operands `+` cannot compute fall back to dispatch, which leaves the call inert.
        val inert = site.invoke(plus, arrayOf<Any?>(1, Symbol("a")))
        assertEquals("(+ 1 a)", inert.toString())
        // Another head misses the cached test and is dispatched as before.
        assertTrue(site.invoke(Symbol("Just"), arrayOf<Any?>(Symbol("v"))) is Expression)
        // Loading another program invalidates what the site learned.
        JettaLinkRegistry.load(Files.createTempDirectory("jcs"), "none", javaClass.classLoader)
        assertEquals(Grounded(5), site.invoke(plus, arrayOf<Any?>(2, 3)))
    }
}
