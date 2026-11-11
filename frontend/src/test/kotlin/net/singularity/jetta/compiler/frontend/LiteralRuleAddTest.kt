package net.singularity.jetta.compiler.frontend

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Run
import net.singularity.jetta.compiler.frontend.rewrite.declareLiteralRuleAdds
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertSame

/** `declareLiteralRuleAdds`: which `!(add-atom &self (= …))` runs become declarations; see tests/hyperon/h20. */
class LiteralRuleAddTest : BaseFrontendTest() {
    private fun rewrite(code: String): List<Atom> =
        declareLiteralRuleAdds(justParse(code).code) { false }

    @Test
    fun literalAddBecomesADeclarationInPlace() {
        val code = rewrite(
            """
            !(add-atom &self (= (fib _n) (if (< _n 2) _n (+ (fib (- _n 1)) (fib (- _n 2))))))
            !(fib 10)
            """
        )
        assertEquals(3, code.size)
        assertEquals("(= (fib \$n) (if (< \$n 2) \$n (+ (fib (- \$n 1)) (fib (- \$n 2)))))", code[0].toString())
        // The run stays, as `!()`, so the runs keep their count and the last one its result.
        assertEquals(0, ((code[1] as Run).expression as Expression).atoms.size)
        assertEquals("!(fib 10)", code[2].toString())
    }

    @Test
    fun aRunAboveThatReachesTheHeadKeepsTheAdd() {
        // `(callh 1)` above the add must see `(h 1)` inert, which a compiled `h` cannot answer.
        val source = justParse(
            """
            (= (callh _y) (h _y))
            !(callh 1)
            !(add-atom &self (= (h _x) (+ _x 1)))
            """
        ).code
        assertEquals(source, declareLiteralRuleAdds(source) { false })
    }

    @Test
    fun anotherEditOfTheHeadKeepsTheAdd() {
        val source = justParse(
            """
            !(add-atom &self (= (r _x) (- _x 1)))
            !(remove-atom &self (= (r _x) (- _x 1)))
            """
        ).code
        assertEquals(source, declareLiteralRuleAdds(source) { false })
    }

    @Test
    fun anEditOfAnUnknownAtomKeepsEveryAdd() {
        // `(add-atom &self _a)` may add a rule for any head.
        val source = justParse(
            """
            (= (put _a) (add-atom &self _a))
            !(add-atom &self (= (k _x) (* _x 2)))
            """
        ).code
        assertSame(source, declareLiteralRuleAdds(source) { false })
    }
}
