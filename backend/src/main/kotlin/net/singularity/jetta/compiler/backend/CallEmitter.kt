package net.singularity.jetta.compiler.backend

import net.singularity.jetta.compiler.frontend.ir.*
import net.singularity.jetta.compiler.frontend.resolve.*
import org.objectweb.asm.Label
import org.objectweb.asm.Opcodes
import org.objectweb.asm.Type
import org.objectweb.asm.commons.LocalVariablesSorter

/**
 * Applications: static calls with their argument conventions, multi-owner calls, lambda
 * application and `JettaCallSite` dispatch.
 */
internal class CallEmitter(scope: EmitScope) : EmitScope by scope {
    internal fun emitCall(
        mv: LocalVariablesSorter,
        functionName: String,
        arguments: List<Atom>,
        resolved: ResolvedSymbol?
    ) {
        val (jvmSymbol, _) = resolved ?: throw UnresolvedSymbolError(functionName)
        if (resolved.alternatives.isNotEmpty()) {
            emitMultiOwnerCall(mv, jvmSymbol, resolved.alternatives, functionName, arguments)
            return
        }
        val call = Expression(listOf(Symbol(functionName)) + arguments)
        arguments.forEachIndexed { index, arg ->
            emitArgument(mv, jvmSymbol, index, arg, call)
        }
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            jvmSymbol.owner,
            jvmSymbol.name,
            jvmSymbol.descriptor,
            false
        )
        // A void callee still leaves a value (null) for the consuming context.
        if (jvmSymbol.descriptor.endsWith(")V")) {
            mv.visitInsn(Opcodes.ACONST_NULL)
        }
    }

    /** Emit argument [index] of [call] to [jvmSymbol], coerced to that parameter's shape. */
    private fun emitArgument(
        mv: LocalVariablesSorter,
        jvmSymbol: JvmMethod,
        index: Int,
        arg: Atom,
        call: Expression,
    ) {
        val argType = arg.type
        if (jvmSymbol.isParameterBooleanType(index) && arg is Symbol &&
            (arg.name == "True" || arg.name == "False")
        ) {
            // A `True`/`False` literal into a primitive `Z` parameter.
            emitLoadBoolean(arg.name == "True")
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression && values.isForcedHeldParam(arg)) {
            // `(__force $x)` into a slot the callee also holds unevaluated: pass the term `$x`.
            emitAtom(mv, arg.atoms[1], null, false)
        } else if (jvmSymbol.isParameterInertAtom(index) && arg is Expression) {
            // A fully-inert Atom parameter (e.g. `get-type`): quote the term structurally, with no
            // nested call evaluated, so `(get-type (drop (Cons 1 Nil)))` types the application.
            //
            // And no inert type check: the callee must see the term as written, not its
            // `(Error … (BadArgType …))`. The reference answers `[]` for
            // `!(get-type (Cons 5 (Cons "6" Nil)))` while the bare run is that error.
            values.emitQuote(mv, arg, typeCheck = false)
        } else if (index in jvmSymbol.templateAtomParams && arg is Expression && isTemplate(arg)) {
            // A user function's literal `Atom` parameter handed a template (a term with a variable
            // nothing in scope binds): quote it. A computable argument is still reduced, see
            // `JvmMethod.templateAtomParams`.
            values.emitQuote(mv, arg)
        } else if (jvmSymbol.isParameterAtomType(index) && arg is Symbol && arg.name.startsWith("&")) {
            // A space reference into an `Atom` parameter. Builtins take spaces as a bare String
            // (`Object` slot), but `Atom` is an interface, so the verifier would let a String in to
            // fail later. Pass the Symbol form, which `resolveSpaceName` also reads. `&self` is
            // resolved here to this module's space, not to whichever program is running.
            values.emitQuote(mv, Symbol(if (arg.name == Predefined.SELF) moduleSpaceName else arg.name))
        } else if (jvmSymbol.isParameterAtomType(index) && argType is GroundedType && argType.isGroundedValue()) {
            // A grounded value (literal or computed, `(g (+ 1 $x))`) into an `Atom` parameter is
            // evaluated and wrapped in a Grounded. The descriptor's `Atom` is also the erasure of
            // every unknown type (`Number`, `Nat`, …), so reducing is right except for a parameter
            // declared literally `Atom`; inert builtins are handled above.
            values.emitGroundedValueArg(mv, arg, argType)
        } else {
            emitAtom(mv, arg, null, false, jvmSymbol.doesParameterHaveAnyType(index))
            // A number of unknown kind into a primitive, Atom or Expression parameter.
            if (argType == GroundedType.NUMBER) {
                emitNumberConversion(mv, argType, jvmSymbol.parameterType(index))
                return
            }
            // A number of another primitive kind: `(f 3)` passes a Long literal to an Int `f`.
            if (emitPrimitiveNumberConversion(mv, stackShapeType(arg), jvmSymbol.parameterType(index))) return
            narrowArgumentToExpression(mv, jvmSymbol, index, argType, call)
            // A lambda call typed Any/Atom may already have left the primitive.
            if (stackShapeType(arg)?.isGroundedValue() != true) unwrapArgumentToPrimitive(mv, jvmSymbol, index, argType)
        }
    }

    /**
     * Unwrap an `Atom`- or `Any`-typed argument (e.g. a pattern-bound `$it1`) passed to a
     * primitive parameter, the way an `Any` slot is read: either envelope, a `Grounded` or a bare box.
     */
    private fun unwrapArgumentToPrimitive(mv: LocalVariablesSorter, jvmSymbol: JvmMethod, index: Int, argType: Atom?) {
        if (argType != GroundedType.ATOM && argType != GroundedType.ANY) return
        val primitive = when (jvmSymbol.descriptor.parseDescriptor()[index]) {
            "I" -> GroundedType.INT
            "J" -> GroundedType.LONG
            "D" -> GroundedType.DOUBLE
            "Z" -> GroundedType.BOOLEAN
            else -> return
        }
        unwrapReferenceToPrimitive(mv, primitive)
    }

    /**
     * Narrow an argument whose static type is the erased `Atom`/`Object` to an `Expression`
     * parameter, e.g. a `$tail` destructured from `(($pattern $template) $tail)`; the verifier
     * would reject the call otherwise. A value that is not an expression goes to
     * `TypeChecks.expressionArgument`, which answers the reference's `BadArgType` for a grounded
     * value; the [call] term is built only then. A statically grounded value is resolved away
     * (`Context.badExpressionArgument`) and a `SeqType` is a different bridge, so both are left alone.
     */
    private fun narrowArgumentToExpression(
        mv: LocalVariablesSorter,
        jvmSymbol: JvmMethod,
        index: Int,
        argType: Atom?,
        call: Expression,
    ) {
        if (!jvmSymbol.isParameterExpressionType(index)) return
        if (argType == GroundedType.EXPRESSION) return
        if (argType is SeqType) return
        if (argType is GroundedType && argType.isGroundedValue()) return
        val expression = "net/singularity/jetta/compiler/frontend/ir/Expression"
        val ok = Label()
        val done = Label()
        mv.visitInsn(Opcodes.DUP)
        mv.visitTypeInsn(Opcodes.INSTANCEOF, expression)
        mv.visitJumpInsn(Opcodes.IFNE, ok)
        values.emitQuote(mv, call, typeCheck = false)
        emitLoadInt(index + 1)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC, RuntimeNames.TYPE_CHECKS, "expressionArgument",
            "(Ljava/lang/Object;L$expression;I)L$expression;", false,
        )
        mv.visitJumpInsn(Opcodes.GOTO, done)
        mv.visitLabel(ok)
        mv.visitTypeInsn(Opcodes.CHECKCAST, expression)
        mv.visitLabel(done)
    }

    /**
     * A name several visible modules define: invoke every owner and collect one bag, as the
     * reference unions all `(= …)` rules of a name. The owners share [primary]'s descriptor and
     * are scalar (`Context.visibleAlternativeOwners`). Arguments are evaluated once, into locals,
     * so an effectful argument is not repeated per owner.
     */
    private fun emitMultiOwnerCall(
        mv: LocalVariablesSorter,
        primary: JvmMethod,
        alternatives: List<JvmMethod>,
        functionName: String,
        arguments: List<Atom>,
    ) {
        val call = Expression(listOf(Symbol(functionName)) + arguments)
        val paramTypes = Type.getArgumentTypes(primary.descriptor)
        val argSlots = arguments.mapIndexed { index, arg ->
            emitArgument(mv, primary, index, arg, call)
            val type = paramTypes[index]
            val slot = mv.newLocal(type)
            mv.visitVarInsn(type.getOpcode(Opcodes.ISTORE), slot)
            slot to type
        }
        val owners = listOf(primary) + alternatives
        val returnType = Type.getReturnType(primary.descriptor)
        val bag = mv.newLocal(Type.getObjectType("[Ljava/lang/Object;"))
        emitLoadInt(owners.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        mv.visitVarInsn(Opcodes.ASTORE, bag)
        owners.forEachIndexed { index, owner ->
            mv.visitVarInsn(Opcodes.ALOAD, bag)
            emitLoadInt(index)
            argSlots.forEach { (slot, type) -> mv.visitVarInsn(type.getOpcode(Opcodes.ILOAD), slot) }
            mv.visitMethodInsn(Opcodes.INVOKESTATIC, owner.owner, owner.name, owner.descriptor, false)
            boxJvmPrimitive(mv, returnType)
            mv.visitInsn(Opcodes.AASTORE)
        }
        mv.visitVarInsn(Opcodes.ALOAD, bag)
        mv.visitMethodInsn(
            Opcodes.INVOKESTATIC,
            "java/util/Arrays",
            "asList",
            "([Ljava/lang/Object;)Ljava/util/List;",
            false
        )
    }

    /** Box the primitive on top of the stack by its JVM [OperatorEmitter.type]; a reference is left alone. */

    /**
     * Packs [arguments] into a new `Object[]` left on the stack; [emitElement] pushes argument `i`
     * as a reference (by default the value, boxed if primitive).
     */
    private fun emitArgArray(
        mv: LocalVariablesSorter,
        arguments: List<Atom>,
        emitElement: (Int, Atom) -> Unit = { _, arg ->
            emitAtom(mv, arg, null, false)
            boxIfNeeded(mv, arg.type as? GroundedType)
        },
    ) {
        emitLoadInt(arguments.size)
        mv.visitTypeInsn(Opcodes.ANEWARRAY, "java/lang/Object")
        arguments.forEachIndexed { i, arg ->
            mv.visitInsn(Opcodes.DUP)
            emitLoadInt(i)
            emitElement(i, arg)
            mv.visitInsn(Opcodes.AASTORE)
        }
    }

    /**
     * `JettaCallSite` dispatch of the head and `Object[]` arguments on the stack; the space name to
     * query for `(= …)` rules is the static bootstrap argument.
     */
    private fun emitCallSiteDispatch(mv: LocalVariablesSorter) {
        mv.visitInvokeDynamicInsn(
            "apply",
            "(Ljava/lang/Object;[Ljava/lang/Object;)Ljava/lang/Object;",
            CALL_SITE_BOOTSTRAP_HANDLE,
            moduleSpaceName,
        )
    }

    /**
     * Inline lambda application `((\\ params body) args)`, the shape every `let` desugars to:
     * create the `JettaFunction` (indy), pack the args into an `Object[]`, call `apply`.
     */
    internal fun emitInlineLambdaCall(mv: LocalVariablesSorter, lambda: Lambda, arguments: List<Atom>) {
        emitAtom(mv, lambda, null, false)
        emitArgArray(mv, arguments) { i, arg ->
            val argType = arg.type as? GroundedType
            val paramType = lambda.params.getOrNull(i)?.type
            if ((paramType == GroundedType.ATOM || paramType == GroundedType.EXPRESSION) &&
                argType != null && argType.isGroundedValue()
            ) {
                // A value bound to an `Atom` lambda parameter (`(let* (($X $N)) …)` over an `Int`)
                // must arrive as an Atom.
                values.emitGroundedValueArg(mv, arg, argType)
            } else if (argType == GroundedType.NUMBER && (paramType == GroundedType.ATOM || paramType == GroundedType.EXPRESSION)) {
                // A number of unknown kind is a raw box or an atom; an `Atom` parameter takes the atom.
                emitAtom(mv, arg, null, false)
                emitNumberConversion(mv, argType, paramType)
            } else {
                emitAtom(mv, arg, null, false)
                boxIfNeeded(mv, argType)
            }
        }
        mv.visitMethodInsn(
            Opcodes.INVOKEINTERFACE,
            RuntimeNames.JETTA_FUNCTION,
            "apply",
            "([Ljava/lang/Object;)Ljava/lang/Object;",
            true,
        )
        val returnType = lambda.returnType as? GroundedType
        if (returnType != null) {
            unboxIfNeeded(mv, returnType)
        }
    }

    /**
     * Variable-headed application with no static ArrowType, dispatched through the
     * [net.singularity.jetta.runtime.functions.JettaCallSite] bootstrap: a compiled lambda
     * head is applied, anything else is reduced by space rules or left inert.
     */
    internal fun emitDispatchCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val slot = destructuredLocals[variable.name]
        if (slot != null) {
            mv.visitVarInsn(Opcodes.ALOAD, slot)
        } else {
            emitLoadVar(mv, variable, function.params)
        }
        emitArgArray(mv, arguments)
        emitCallSiteDispatch(mv)
    }

    /**
     * Dispatch `(head args…)` whose head is not a callable slot: an Expression head (the curried
     * `(((curry +) 2) 3)`) or `=` in a value position. Like [emitDispatchCall], but the head is
     * built as an Atom; at runtime JettaCallSite rewrites the whole term by space `(= …)` rules
     * or returns it inert.
     */
    internal fun emitExpressionHeadDispatchCall(mv: LocalVariablesSorter, atom: Expression) {
        val head = atom.atoms.first()
        val arguments = atom.atoms.drop(1)
        // A resolved single-valued head call is evaluated: its effects must run (the hide idiom
        // `((add-atom …) (add-atom …))`), and its value may be what makes the term a redex
        // (`((is-socrates) Human)` with `(= (is-socrates) (curry-a is Socrates))`). Any other
        // head (unresolved, or multivalued) is quoted, with nested scalar calls evaluated.
        val headExpr = head as? Expression
        val headResolved = headExpr?.resolved
        if (headResolved != null && !headResolved.isMultiValued) {
            emitAtom(mv, head, null, false)
            boxIfNeeded(mv, head.type as? GroundedType)
        } else {
            values.emitQuote(mv, head, evalCalls = true)
        }
        emitArgArray(mv, arguments)
        emitCallSiteDispatch(mv)
    }

    /**
     * Variable-headed application whose head carries a declared [ArrowType].
     *
     * The declaration is only a promise: the verifier treats the `JettaFunction` interface as
     * `Object`, and ordinary MeTTa passes non-functions there, e.g. `(fmap (curry-a + 2) …)` hands
     * an inert curried term to an arrow parameter. So a real `JettaFunction` takes the interface
     * call and anything else goes through the JettaCallSite dispatcher, as in [emitDispatchCall].
     * Both arms return `Object` and share the trailing unbox to the arrow's return type.
     */
    internal fun emitLambdaCall(mv: LocalVariablesSorter, variable: Variable, arguments: List<Atom>) {
        val index = function.getParameterIndex(variable)
        if (index < 0) throw IllegalArgumentException(variable.toString())
        val arrowType = variable.type as ArrowType
        // Pack the arguments once, into a local both arms read.
        emitArgArray(mv, arguments)
        val argsSlot = mv.newLocal(Type.getObjectType("[Ljava/lang/Object;"))
        mv.visitVarInsn(Opcodes.ASTORE, argsSlot)

        val dispatch = Label()
        val done = Label()
        mv.visitVarInsn(Opcodes.ALOAD, index)
        mv.visitInsn(Opcodes.DUP)
        mv.visitTypeInsn(Opcodes.INSTANCEOF, arrowType.getJvmInterfaceName())
        mv.visitJumpInsn(Opcodes.IFEQ, dispatch)
        mv.visitVarInsn(Opcodes.ALOAD, argsSlot)
        mv.visitMethodInsn(
            Opcodes.INVOKEINTERFACE,
            arrowType.getJvmInterfaceName(),
            "apply",
            arrowType.getApplyJvmPlainDescriptor(),
            true
        )
        mv.visitJumpInsn(Opcodes.GOTO, done)
        mv.visitLabel(dispatch)
        mv.visitVarInsn(Opcodes.ALOAD, argsSlot)
        emitCallSiteDispatch(mv)
        mv.visitLabel(done)
        val returnType = arrowType.types.last() as? GroundedType
        if (returnType != null) {
            unboxIfNeeded(mv, returnType)
        }
    }

    /**
     * Whether [atom] is a template here: it mentions a variable that is neither a parameter nor a
     * destructured local, so it cannot be computed (`(> $v 1)` in `filter-atom`, as opposed to
     * `(add-atom &kb (Green $x))` with `$x` bound). Same rule as `JettaJit.eval`.
     */
    private fun isTemplate(atom: Atom): Boolean = atom.anyInExpressions {
        it is Variable && destructuredLocals[it.name] == null && function.params.none { p -> p.name == it.name }
    }
}
