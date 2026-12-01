package net.singularity.jetta.compiler.frontend.ir

enum class GroundedType(private val typeName: String, override val position: SourcePosition? = null) : Atom {
    INT("Int"),
    LONG("Long"),
    BOOLEAN("Boolean"),
    DOUBLE("Double"),
    /**
     * hyperon's `Number` where its kind is not known statically: an `Object` holding a raw
     * `java.lang.Number`, or an atom (a `Grounded` number, or a non-number a `Number` parameter
     * accepted). Arithmetic over it goes through the runtime's `Numbers`.
     */
    NUMBER("Number"),
    STRING("String"),
    ANY("Any"),
    UNIT("Unit"),
    SPACE("Space"),
    ATOM("Atom"),
    EXPRESSION("Expression"),
    LIST("List"),
    NOTHING("Nothing");

    override val id: Int = -1

    override var type: Atom? = null

    override fun toString(): String = typeName
}