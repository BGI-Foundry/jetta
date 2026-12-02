package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare

/**
 * A top-level `!`-run answered an `(Error …)` term, which ends the program.
 *
 * The reference switches its runner to `MettaRunnerMode::TERMINATE`; the compiled equivalent is
 * a throw out of `__main`, so the later runs never execute. Carries the error atom itself so a
 * host can inspect the term.
 */
class MettaError(val error: Any?) : RuntimeException("$error")

/**
 * MeTTa-level errors: the `(Error <term> <detail>)` convention shared by the runtime's grounded
 * operations, the eval-time type check, and the standard library's `if-error`.
 */
object Errors {

    /** Head symbol of an error term — hyperon's `ERROR_SYMBOL`. */
    const val ERROR = "Error"

    /** Detail symbol of a recursion-bound error — hyperon's `STACK_OVERFLOW_SYMBOL`. */
    const val STACK_OVERFLOW = "StackOverflow"

    /**
     * Whether [value] is an error term: an expression whose head is the symbol `Error`.
     *
     * Deliberately shallow, matching hyperon's `atom_is_error`: `(foo (Error …))` is ordinary data.
     */
    @JvmStatic
    fun isError(value: Any?): Boolean {
        val atom = value.bare()
        return atom is Expression && atom.atoms.isNotEmpty() &&
            (atom.atoms.first() as? Symbol)?.name == ERROR
    }

    /**
     * The first error term in a run's result, or `null`. A multivalued result is searched element
     * by element: hyperon terminates when any element is an error.
     */
    @JvmStatic
    fun firstError(value: Any?): Any? = when (value) {
        is BoundAtom -> firstError(value.atom)
        is List<*> -> value.firstNotNullOfOrNull { firstError(it) }
        else -> if (isError(value)) value else null
    }

    /**
     * What a top-level `!`-run throws when it runs out of stack — the answer generated
     * `__main_<k>` gives from its `StackOverflowError` handler.
     *
     * With no `max-stack-depth` set, the original `StackOverflowError` is returned unchanged.
     * With a bound set, the run answers `(Error <run> StackOverflow)`, which ends the program like
     * any top-level error.
     *
     * The bound's unit diverges deliberately: the reference counts minimal-MeTTa instructions
     * (`max-stack-depth 200` ≈ six levels of `fac`); here N bounds MeTTa calls, enforced by the
     * thread's stack size (see `DeepStack`) rather than a counter in every prologue.
     *
     * `<run>` is the compiler's rendering of the run, as a `Grounded` string; the reference puts
     * an inner `(metta …)` frame there, which compiled code does not have.
     */
    @JvmStatic
    fun stackOverflow(error: StackOverflowError, run: String): Throwable {
        if (Pragmas.maxStackDepth() == 0) return error
        return MettaError(Expression(Symbol(ERROR), Grounded(run), Symbol(STACK_OVERFLOW)))
    }

    /**
     * Called by generated `__main` on the result of every top-level `!`-run, in order.
     *
     * An error stops the program, as it stops the reference script: `!(println! first)`
     * `!(+ 5 "S")` `!(println! third)` prints `first` and the error, never `third`. The last run is
     * checked too, since the error is then the program's visible outcome.
     */
    @JvmStatic
    fun checkRunResult(value: Any?) {
        val error = firstError(value) ?: return
        throw MettaError(error)
    }
}
