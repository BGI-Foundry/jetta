package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression

object IO {
    /**
     * `println!` — the method name is the MeTTa name (`Context.addSystemFunction` keys system
     * functions by it).
     *
     * Returns the unit `()`: the reference stdlib sequences prints as `(let () (println! …) NEXT)`,
     * and a print may sit in a value position.
     */
    @JvmStatic
    fun `println!`(value: Any): Atom {
        kotlin.io.println(value)
        return Expression(emptyList())
    }
}
