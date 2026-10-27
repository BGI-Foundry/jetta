package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol

/**
 * `pragma!` — the reference interpreter's runtime mode flags, and the settings they write.
 *
 * Modelled on `PragmaOp` (`lib/src/metta/runner/stdlib/core.rs`): the key must be a symbol, the
 * value is stored as written, and the call answers the unit atom. The three documented keys are
 * `type-check auto`, `interpreter bare-minimal` and `max-stack-depth <number>`.
 *
 * Only `max-stack-depth` is acted on; the other keys are recorded and unread. In the reference,
 * `type-check auto` gates only a top-level pre-check, while the per-evaluation type check is
 * unconditional there as here, so honouring it would change no answer.
 *
 * Settings are per program ([reset] from `JettaProgram.init`); one running program per JVM.
 */
object Pragmas {

    const val MAX_STACK_DEPTH = "max-stack-depth"

    private val settings = mutableMapOf<String, Atom>()

    @Volatile
    private var maxStackDepth: Int = 0

    /** Called by `JettaProgram.init`, so one program's pragmas cannot leak into the next. */
    @JvmStatic
    fun reset() {
        settings.clear()
        maxStackDepth = 0
    }

    /** The current recursion bound in MeTTa calls; `0` means no bound, as in the reference. */
    @JvmStatic
    fun maxStackDepth(): Int = maxStackDepth

    /** The value a key holds, or `null`. */
    @JvmStatic
    fun setting(key: String): Atom? = settings[key]

    /**
     * `(pragma! <key> <value>)`. Both arguments are inert.
     *
     * Answers the unit atom `()`, or, as the reference does, an error term when the value does
     * not fit the key: `(Error (pragma! max-stack-depth -12) UnsignedIntegerIsExpected)`. At top
     * level such an error ends the program (see [Errors]).
     */
    @JvmStatic
    fun `pragma!`(key: Atom, value: Atom): Atom {
        val name = (JettaProgram.deref(key) as? Symbol)?.name
            ?: return error(key, value, "pragma! expects symbol atom as a key")
        if (name == MAX_STACK_DEPTH) {
            val depth = unsignedIntOrNull(value)
                ?: return error(key, value, "UnsignedIntegerIsExpected")
            maxStackDepth = depth
        }
        settings[name] = value
        return Expression(emptyList())
    }

    /**
     * The value as a non-negative Int, or `null`. Parsed from its text (as the reference parses
     * `value.to_string()`), since it may arrive as `Grounded<Int>` or as a digits `Symbol`.
     */
    private fun unsignedIntOrNull(value: Atom): Int? {
        val text = when (val v: Any = value) {
            is Grounded<*> -> v.value?.toString()
            is Symbol -> v.name
            else -> v.toString()
        }
        val parsed = text?.toIntOrNull() ?: return null
        return if (parsed < 0) null else parsed
    }

    private fun error(key: Atom, value: Atom, message: String): Atom =
        Expression(
            Symbol(Errors.ERROR),
            Expression(Symbol("pragma!"), key, value),
            Symbol(message),
        )
}
