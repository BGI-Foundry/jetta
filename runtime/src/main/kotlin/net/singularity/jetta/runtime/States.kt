package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.runtime.JettaProgram.UNIT_ATOM
import net.singularity.jetta.runtime.functions.JettaCallSite
import net.singularity.jetta.runtime.functions.TypeEngine

/**
 * Mutable state (`new-state`, `get-state`, `change-state!`) and the `bind!` tokens that name it.
 *
 * A state is a mutable [StateCell] wrapped in a Grounded atom. `bind!` names it via a token;
 * `get-state`/`change-state!` accept either that token (a Symbol, resolved through the registry) or
 * the state atom directly. The value arguments are stored as data (ATOM params suppress
 * reduction), matching hyperon.
 */
object States {
    /** Tokens bound by `bind!` (token name → bound atom, typically a state cell). */
    private val tokens = java.util.concurrent.ConcurrentHashMap<String, Atom>()

    /** Called by [JettaProgram.init]. */
    internal fun reset() = tokens.clear()

    /**
     * Replace every `bind!`-registered token in [atom] with the atom it names, recursing into
     * sub-expressions. Free when no token is bound.
     */
    @JvmStatic
    fun derefDeep(atom: Atom): Atom {
        if (tokens.isEmpty()) return atom
        // Widened to Any for the same reason as [cellOf]: a `&`-name reaching a value position
        // is a bare String, even where the parameter is typed Atom.
        return when (val t: Any = atom) {
            is Symbol -> tokens[t.name] ?: atom
            is String -> tokens[t] ?: atom
            is Expression -> {
                var changed = false
                val mapped = t.atoms.map { sub: Atom ->
                    val d = derefDeep(sub)
                    if (d !== sub) changed = true
                    d
                }
                if (changed) Expression(mapped) else atom
            }
            else -> atom
        }
    }

    /**
     * Shallow [derefDeep] for a single VALUE: a `&`-token reaching a value position is a bare
     * String (codegen's space-reference convention), a quoted one is a [Symbol]. Anything the
     * registry does not know is returned unchanged.
     */
    @JvmStatic
    fun deref(value: Any?): Any? {
        if (tokens.isEmpty()) return value
        return when (value) {
            is String -> tokens[value] ?: value
            is Symbol -> tokens[value.name] ?: value
            else -> value
        }
    }

    /** `new-state` — create a fresh mutable cell holding [value]. */
    @JvmStatic
    fun `new-state`(value: Atom): Atom = Grounded(StateCell(value))

    /**
     * `bind!` — bind [token] (a Symbol name) to [value] in the token registry. [value] is
     * reduced at the call site (ANY param), so `(bind! s (new-state x))` stores the cell.
     */
    @JvmStatic
    fun `bind!`(token: Atom, value: Any?): Atom {
        val name = (token as? Symbol)?.name ?: token.toString()
        tokens[name] = value.bare() as Atom
        return UNIT_ATOM
    }

    /** `get-state` — the current value of the state [token] refers to (or is). */
    @JvmStatic
    fun `get-state`(token: Atom): Atom =
        cellOf(token)?.value ?: nonReducedState("get-state", token)

    /**
     * `change-state!` — set the state's value to [newValue]; returns the state atom.
     *
     * A state is typed by its content (`(StateMonad T)`), and, as in hyperon, a write of a
     * different type answers `(Error (change-state! …) (BadArgType 2 T <new type>))` and
     * leaves the cell unchanged. Untyped content is `%Undefined%`, which unifies with
     * anything.
     */
    @JvmStatic
    fun `change-state!`(token: Atom, newValue: Any?): Atom {
        val cell = cellOf(token) ?: return nonReducedState("change-state!", token)
        val value = asAtom(newValue)
        val state: Atom = Grounded(cell)
        val callExpr = Expression(listOf(Symbol("change-state!"), state, value))
        TypeEngine.checkApp(callExpr, JettaProgram.selfAtoms())?.let { return TypeEngine.errorExpr(callExpr, it) }
        cell.value = value
        return state
    }

    /** Coerce a runtime value to an [Atom]: unwrap a [BoundAtom], box a raw primitive. */
    private fun asAtom(value: Any?): Atom = when (value) {
        is BoundAtom -> asAtom(value.atom)
        is Atom -> value
        else -> Grounded(value)
    }

    /** Resolve a state token/atom to its [StateCell]: a bound Symbol via [tokens], or a state atom directly. */
    private fun cellOf(token: Atom): StateCell? {
        // Widen to Any: a `&`-prefixed token is lowered to its bare String name, so the
        // runtime value can be a String even though the parameter is typed Atom.
        val resolved: Any? = when (val t: Any = token) {
            is Symbol -> tokens[t.name] ?: t
            is BoundAtom -> t.atom
            is String -> tokens[t]
            else -> t
        }
        ((resolved as? Grounded<*>)?.value as? StateCell)?.let { return it }
        // The state may be addressed by an expression a `=` rule rewrites to it, a rule
        // installed at run time (`(add-atom &self (= (status (Goal $g)) <state>))`), so the
        // argument arrives inert. Reduce it against the live space and retry.
        if (resolved is Expression && resolved.atoms.isNotEmpty()) {
            val reduced = JettaCallSite.reduce(JettaProgram.selfSpaceName, resolved)
            if (reduced !== resolved) return (reduced as? Grounded<*>)?.value as? StateCell
        }
        return null
    }

    private fun nonReducedState(op: String, token: Any?): Atom {
        // `token` may be a bare String (a `&`-name with no state cell); the Expression needs
        // an Atom: a String is a symbol name, anything else is wrapped grounded.
        val tokenAtom: Atom = when (token) {
            is Atom -> token
            is String -> Symbol(token)
            else -> Grounded(token)
        }
        return Expression(listOf(Symbol(op), tokenAtom))
    }
}
