package net.singularity.jetta.runtime

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.bare
import net.singularity.jetta.runtime.JettaProgram.UNIT_ATOM

/**
 * `get-doc` and `help!`. The `@doc` and `:` forms reach the running space as ordinary facts;
 * `get-doc` queries them and assembles the `@doc-formal` structure hyperon's reference suite
 * expects, and `help!` prints it.
 */
object Docs {
    private val UNDEF = Symbol("%Undefined%")
    private val EMPTY = Symbol("Empty")

    /** `(@ tag …)` — an annotation Expression whose tag Symbol is [tag]. */
    private fun isAnn(a: Atom, tag: String): Boolean =
        a is Expression && a.atoms.size >= 2 &&
            (a.atoms[0] as? Special)?.value == Predefined.ANNOTATION &&
            (a.atoms[1] as? Symbol)?.name == tag

    /** `(: subject T)` — a type fact declaring the type of [subject]. */
    private fun isTypeFact(a: Atom, subject: Atom): Boolean =
        a is Expression && a.atoms.size >= 3 &&
            (a.atoms[0] as? Special)?.value == Predefined.TYPE &&
            a.atoms[1] == subject

    /** Build `(@ tag rest…)`. */
    private fun ann(tag: String, vararg rest: Atom): Expression =
        Expression(atoms = listOf(Special(Predefined.ANNOTATION), Symbol(tag)) + rest)

    /** The value of the first `(@ tag value …)` clause among [clauses]. */
    private fun field(clauses: List<Atom>, tag: String): Atom? =
        (clauses.firstOrNull { isAnn(it, tag) } as? Expression)?.atoms?.getOrNull(2)

    private fun docFormal(slots: List<Atom>): Atom =
        Expression(atoms = listOf(Special(Predefined.ANNOTATION), Symbol("doc-formal")) + slots)

    /**
     * `get-doc <atom>` — return the `@doc-formal` documentation structure for [atom], or the
     * symbol `Empty` if it is undocumented. The argument is unreduced (`Atom` meta-type).
     *
     * `@kind` is `function` when the `@doc` body carries an `@params` clause, else `atom`.
     * Type slots come from the `:` fact for the subject; when there is none they are the
     * symbol `%Undefined%`.
     */
    @JvmStatic
    fun `get-doc`(atom: Atom): Atom {
        val subject = atom.bare()
        val atoms = JettaProgram.selfAtoms()
        val doc = atoms.firstOrNull {
            isAnn(it, "doc") && (it as Expression).atoms.getOrNull(2) == subject
        } as? Expression ?: return EMPTY
        val body = doc.atoms.drop(3)
        val declType: Atom? = (atoms.firstOrNull { isTypeFact(it, subject) } as? Expression)
            ?.atoms?.getOrNull(2)
        return if (body.any { isAnn(it, "params") }) buildFunctionDoc(subject, declType, body)
        else buildAtomDoc(subject, declType, body)
    }

    /**
     * Function-kind doc. Splits an arrow `(-> A … R)` from the `:` fact into per-parameter
     * arg types + a return type; when no arrow type is known every slot is `%Undefined%`.
     * The `@desc` clause and each `@param`/`@return` description string are reused verbatim
     * from the input so structural (`Grounded<String>`) equality holds.
     */
    private fun buildFunctionDoc(item: Atom, declType: Atom?, body: List<Atom>): Atom {
        val arrow = (declType as? Expression)?.atoms
            ?.takeIf { (it.firstOrNull() as? Special)?.value == Predefined.ARROW }
        val argTypes = arrow?.subList(1, arrow.size - 1).orEmpty()
        val params = (field(body, "params") as? Expression)?.atoms.orEmpty().mapIndexed { i, p ->
            val desc = (p as? Expression)?.atoms?.getOrNull(2) ?: UNDEF
            ann("param", ann("type", argTypes.getOrNull(i) ?: UNDEF), ann("desc", desc))
        }
        return docFormal(
            listOfNotNull(
                ann("item", item),
                ann("kind", Symbol("function")),
                ann("type", declType ?: UNDEF),
                body.firstOrNull { isAnn(it, "desc") },
                ann("params", Expression(atoms = params)),
                ann("return", ann("type", arrow?.last() ?: UNDEF), ann("desc", field(body, "return") ?: UNDEF)),
            )
        )
    }

    /** Atom-kind doc: `(@ doc-formal (@ item X) (@ kind atom) (@ type T) <@desc from body>)`. */
    private fun buildAtomDoc(item: Atom, declType: Atom?, body: List<Atom>): Atom =
        docFormal(
            listOfNotNull(
                ann("item", item),
                ann("kind", Symbol("atom")),
                ann("type", declType ?: UNDEF),
                body.firstOrNull { isAnn(it, "desc") },
            )
        )

    /**
     * `help! <atom>` — print [atom]'s documentation in a human-readable form (a minimal
     * formatter; the reference does not assert the output). Returns the unit atom.
     */
    @JvmStatic
    fun `help!`(atom: Atom): Atom {
        val subject = atom.bare()
        val doc = `get-doc`(subject)
        if (doc == EMPTY) {
            println("Atom $subject: %Undefined% No documentation")
            return UNIT_ATOM
        }
        val slots = (doc as Expression).atoms.drop(2)
        val isFunction = (field(slots, "kind") as? Symbol)?.name == "function"
        println("${if (isFunction) "Function" else "Atom"} $subject: ${field(slots, "type")} ${field(slots, "desc")}")
        if (isFunction) {
            val params = (field(slots, "params") as? Expression)?.atoms.orEmpty()
            if (params.isNotEmpty()) {
                println("Parameters:")
                for (p in params) {
                    val clauses = (p as? Expression)?.atoms.orEmpty()
                    println("  ${field(clauses, "type")} ${field(clauses, "desc")}")
                }
            }
            val ret = slots.firstOrNull { isAnn(it, "return") } as? Expression
            if (ret != null) println("Return: ${ret.atoms.getOrNull(2)} ${field(ret.atoms, "desc")}")
        }
        return UNIT_ATOM
    }
}
