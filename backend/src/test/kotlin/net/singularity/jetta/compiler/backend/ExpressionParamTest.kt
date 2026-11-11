package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.backend.utils.toClasses
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.MettaError
import java.lang.reflect.InvocationTargetException
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

/**
 * A grounded value at an `Expression` parameter is the reference's `BadArgType` (tests/hyperon/h22).
 * Known at compile time it is the call's value; known only at run time it ends the program.
 * Both failed to load (VerifyError) before.
 */
class ExpressionParamTest : EmitterTestBase() {

    private fun run(name: String, code: String) {
        val (result, messageCollector) = compile("$name.metta", code, mapImpl, flatMapImpl) { registerExternals(it) }
        messageCollector.list().forEach(::println)
        assertTrue(messageCollector.list().isEmpty())
        val classes = result.toMap().toClasses()
        JettaProgram.init(name)
        classes[name]!!.getMethod("__main").invoke(null)
    }

    @Test
    fun `a literal value is the error of the call`() = run(
        "ExpressionParamLiteral",
        $$"""
            (: next (-> Expression Number))
            (= (next $e) (+ $e 1))
            !(assertEqualToResult (collapse (next 3)) (((Error (next 3) (BadArgType 1 Expression Number)))))
            !(assertEqualToResult (next (+ 1 2)) (4))
        """.trimIndent()
    )

    @Test
    fun `a value forwarded by an untyped parameter ends the program with the error`() {
        // `$n` is not inferred `Expression` from `next`: the reference names `(next 3)`, not `(forward 3)`.
        val thrown = runCatching {
            run(
                "ExpressionParamForwarded",
                $$"""
                    (: next (-> Expression Number))
                    (= (next $e) (+ $e 1))
                    (= (forward $n) (next $n))
                    !(forward 3)
                """.trimIndent()
            )
        }.exceptionOrNull()
        val error = assertIs<MettaError>(assertIs<InvocationTargetException>(thrown).targetException)
        assertEquals("(Error (next 3) (BadArgType 1 Expression Number))", error.error.toString())
    }
}
