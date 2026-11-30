package net.singularity.jetta.runtime.functions

import net.singularity.jetta.compiler.backend.CompilationResult
import net.singularity.jetta.compiler.backend.DefaultRuntime
import net.singularity.jetta.compiler.backend.Emitter
import net.singularity.jetta.compiler.backend.registerExternals
import net.singularity.jetta.compiler.frontend.MessageCollector
import net.singularity.jetta.compiler.frontend.ParsedSource
import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.BoundAtom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Predefined
import net.singularity.jetta.compiler.frontend.ir.Special
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.hasVariable
import net.singularity.jetta.compiler.frontend.ir.operatorName
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter
import net.singularity.jetta.compiler.frontend.rewrite.preResolutionRewriter
import net.singularity.jetta.runtime.JettaProgram
import net.singularity.jetta.runtime.space.SpaceImpl
import java.util.concurrent.atomic.AtomicInteger

/**
 * JIT-eval primitive: [eval] takes a MeTTa expression as data and reduces it by compiling it
 * to JVM bytecode at call time through the same [Emitter] pipeline the AOT compiler uses,
 * loading the bytecode and invoking it — one code path for build time and call time.
 *
 * With a [JitEnv] installed (the REPL), eval'd code resolves and links against the running
 * program's functions ([newEvalContext]). Without one — a compiled program — the term goes to the
 * runtime [Evaluator] instead, which sees the program's linked functions and rules; a system-only
 * compile could not.
 */
object JettaJit {
    private val counter = AtomicInteger(0)

    /**
     * Heads that BIND the variables under them, so an atom carrying variables is still a runnable
     * program — a `match` pattern being the case reflective eval exists for. Everything else with a
     * variable in it is treated as a template; see [isRunnableProgram].
     */
    private val BINDING_HEADS = setOf("match", "let", "let*", "chain", "unify", "case", "collapse", "collapse-bind")

    private class CompiledEval(val clazz: Class<*>, val entryMethod: String)

    /**
     * Reduce [code] (a MeTTa expression as DATA) to its result bag.
     *
     * Reached from compiled user code as an `INVOKESTATIC` to this method by string name
     * (the `eval` system function registered in `registerExternals`); the argument must
     * arrive inert (e.g. via `(quote …)`), never pre-reduced.
     */
    @JvmStatic
    fun eval(code: Any?): List<Atom> {
        // A result bag means the call site already evaluated the argument (the stdlib's
        // `(eval (if-equal …))` and the like), so `eval` is the identity, as `chain`/`function`/
        // `return` are: a compiler that reduces eagerly has no step to take.
        if (code is List<*>) return normalize(code)
        val atom = code as? Atom ?: return normalize(code)
        // Anything that is not a runnable program is handed back as it stands.
        if (!isRunnableProgram(atom)) return listOf(atom)
        if (ResidualStats.enabled) ResidualStats.hit("eval", atom)
        // Without an env (a compiled program; only the REPL installs one) eval'd code could see no
        // user function, so `(eval (cons-atom g (5)))` stayed `(g 5)`. The runtime evaluator sees
        // them all — linked functions, space rules, grounded operators — as `__force` does.
        val env = JitEnvRegistry.current() ?: return normalize(Evaluator.evaluate(JettaProgram.selfSpaceName, atom))
        // Recompiled every time: the result depends on the program's current rule set.
        val compiled = compile(atom, env)
        val raw = compiled.clazz.getMethod(compiled.entryMethod).invoke(null)
        return normalize(raw)
    }

    /**
     * Minimal MeTTa's `eval` of an application of a rule-defined function: ONE rewrite, its answer
     * left as data — `(eval (ff))` with `(= (ff) (gg))` answers `(gg)`. The compiler routes a source
     * `(eval (f …))` here when every rule of `f` in the file is ordinary (no minimal-MeTTa step in
     * its body), passing the application inert: its arguments are neither evaluated nor
     * type-checked. The rewrite is the space's answer to `(= call $r)`, so a rule added at run time
     * takes part. No rule unifies: the reference keeps `(eval call)` as it stands.
     */
    @JvmStatic
    fun `__eval-step`(call: Atom): List<Atom> {
        val bodies = Evaluator.ruleBodies(JettaProgram.currentSpaceName() ?: JettaProgram.selfSpaceName, call)
        if (bodies.isEmpty()) return listOf(Expression(listOf(Symbol(Predefined.EVAL), call)))
        return bodies.map { if (it is BoundAtom) it.atom else it }
    }

    /**
     * `evalc <atom> <space>` — the reference's space-scoped `eval`. The space argument is
     * ignored: [eval] runs against the current program, i.e. `&self`; another space is not
     * supported.
     */
    @JvmStatic
    fun evalc(code: Any?, space: Any?): List<Atom> = eval(code)

    /**
     * `metta <atom> <type> <space>` — the reference's full interpreter entry point. In hyperon
     * `eval` takes one step and `metta` runs to a fixpoint; a compiled call already runs to one,
     * so this is [eval]. The type and space arguments are ignored; type errors are reported by
     * the eval-time `BadArgType` paths.
     */
    @JvmStatic
    fun metta(code: Any?, type: Any?, space: Any?): List<Atom> = eval(code)

    /**
     * Whether [atom] is a program this compiler can run, as opposed to a value or template to hand
     * back unchanged. It must be:
     *
     *  * an `Expression` — a `Grounded` or `Symbol` is already a value (and a bare-number body has
     *    no type to infer);
     *  * headed by a `Symbol` or `Special` — one headed by a number is a data tuple, like `(3 4)`;
     *  * closed, or headed by a form that binds its own variables ([BINDING_HEADS]). A variable
     *    with no binder makes the atom a template, e.g. `(+ $v 1)` returned by `sealed`.
     *
     * Decided at run time, so `(eval (snippet))` compiles the closed application `snippet` returns.
     */
    private fun isRunnableProgram(atom: Atom): Boolean {
        if (atom !is Expression) return false
        val headName = atom.atoms.firstOrNull().operatorName() ?: return false
        if (headName in BINDING_HEADS) return true
        return !atom.hasVariable()
    }

    /**
     * Compile `code` as the body of a synthetic 0-arg function `(= (__evalN) code)`
     * through the real pipeline, then load it. Like `Compiler.compileMultipleSources`, but the
     * input is already IR and no `__main` is emitted (the synthetic entry is invoked directly).
     */
    private fun compile(code: Atom, env: JitEnv?): CompiledEval {
        val id = counter.getAndIncrement()
        val className = "JettaEval$id"
        val entry = "__eval$id"

        // (= (__evalN) code) — FunctionRewriter turns this into a FunctionDefinition.
        val synthetic = Expression(
            listOf(Special(Predefined.PATTERN), Expression(listOf(Symbol(entry))), code)
        )
        val source = ParsedSource(className, listOf(synthetic))

        val messageCollector = MessageCollector()
        val context = newEvalContext(messageCollector, env)

        // The chain writes the `(= …)` rule into the context's space, which is why that space is a
        // throwaway (see newEvalContext).
        val rewriter = preResolutionRewriter(context, messageCollector)
        val resolved = context.resolve(rewriter.rewrite(source))

        if (messageCollector.hasErrors()) {
            throw JitEvalException(code, messageCollector.list().joinToString("\n") { it.toString() })
        }

        // Bake the caller's space name, not the synthetic class name, into the eval'd code's
        // `&self`/match/dispatch sites, so they route to the running program's live space.
        val results = Emitter(emitMain = false, spaceNameOverride = JettaProgram.currentSpaceName())
            .emit(resolved)
        return CompiledEval(load(results, className, env), entry)
    }

    /**
     * The [Context] eval'd code resolves against — the single point that decides which symbols
     * it can see.
     *
     * With a live [env], fork the program's resolved [Context]: user calls become `INVOKESTATIC`s
     * against the already-compiled owner classes. The fork gets a throwaway space, so the
     * synthetic `(= (__evalN) …)` rule never touches the caller's space.
     *
     * Without an env: a fresh system-only [Context] (`+`, `superpose`, `match`, … but no user
     * functions).
     */
    private fun newEvalContext(messageCollector: MessageCollector, env: JitEnv?): Context {
        env?.let { return it.context.fork(SpaceImpl(), messageCollector) }
        val runtime = DefaultRuntime()
        val context = Context(messageCollector, runtime.mapImpl, runtime.flatMapImpl, SpaceImpl())
        registerExternals(context)
        return context
    }

    /**
     * Define the synthetic classes in a child [ClassLoader] whose parent resolves the runtime
     * classes and, with an [env], the program's compiled classes. Without an env, the parent
     * is JettaJit's own loader.
     *
     * Not hidden classes: `defineHiddenClass` requires the lookup's package, and the synthetic
     * classes are in the default package.
     */
    private fun load(results: List<CompilationResult>, entryClassName: String, env: JitEnv?): Class<*> {
        val parent = env?.classLoader ?: JettaJit::class.java.classLoader
        val loader = EvalClassLoader(parent)
        results.forEach { loader.define(it.className, it.bytecode) }
        return loader.loadClass(entryClassName)
    }

    /**
     * Normalize a compiled function's return value to the `List<Atom>` non-determinism
     * bag every JeTTa result is shaped as: a multivalued body already returns a list, a
     * single-valued one returns a bare value (boxed by reflection) that we wrap.
     */
    private fun normalize(raw: Any?): List<Atom> = when (raw) {
        null -> emptyList()
        is List<*> -> raw.map { toAtom(it) }
        else -> listOf(toAtom(raw))
    }

    private fun toAtom(value: Any?): Atom = when (value) {
        is BoundAtom -> value.atom
        is Atom -> value
        null -> Expression(emptyList())
        else -> Grounded(value)
    }

    private class EvalClassLoader(parent: ClassLoader) : ClassLoader(parent) {
        private val defs = HashMap<String, ByteArray>()

        fun define(name: String, bytecode: ByteArray) {
            defs[name] = bytecode
        }

        override fun findClass(name: String): Class<*> {
            val bytes = defs.remove(name) ?: return super.findClass(name)
            return defineClass(name, bytes, 0, bytes.size)
        }
    }
}

/** Thrown when an `eval`'d expression fails to compile (resolution/codegen errors). */
class JitEvalException(code: Atom, messages: String) :
    RuntimeException("Cannot JIT-eval `$code`:\n$messages")
