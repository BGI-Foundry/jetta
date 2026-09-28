package net.singularity.jetta.repl

import net.singularity.jetta.compiler.backend.CompilationResult
import net.singularity.jetta.compiler.backend.DefaultRuntime
import net.singularity.jetta.compiler.backend.Emitter
import net.singularity.jetta.compiler.backend.JettaRuntime
import net.singularity.jetta.compiler.frontend.*
import net.singularity.jetta.compiler.frontend.resolve.Context
import net.singularity.jetta.compiler.frontend.rewrite.CompositeRewriter
import net.singularity.jetta.compiler.frontend.rewrite.FunctionRewriter
import net.singularity.jetta.compiler.frontend.rewrite.LambdaRewriter
import net.singularity.jetta.compiler.frontend.rewrite.LetRewriter
import net.singularity.jetta.compiler.frontend.rewrite.RewriteException
import net.singularity.jetta.compiler.logger.LogLevel
import net.singularity.jetta.compiler.parser.antlr.AntlrParserFacadeImpl
import net.singularity.jetta.compiler.backend.registerExternals
import net.singularity.jetta.compiler.logger.LogConfig
import net.singularity.jetta.runtime.MettaError
import net.singularity.jetta.runtime.functions.JitEnv
import net.singularity.jetta.runtime.functions.JitEnvRegistry
import net.singularity.jetta.runtime.space.SpaceImpl
import java.io.File
import java.lang.reflect.InvocationTargetException

class ReplImpl(runtime: JettaRuntime = DefaultRuntime(), logLevel: LogLevel = LogLevel.DEBUG) : Repl {
    private var counter = 0
    private val classLoader = ByteArrayReplClassLoader()

    private val messageCollector = MessageCollector()

    private val context = Context(messageCollector, runtime.mapImpl, runtime.flatMapImpl, SpaceImpl())

    init {
        LogConfig.level = logLevel
        registerExternals(context)
    }

    override fun eval(code: String): EvalResult {
        context.clearMessages()
        val filename = createFilename()
        val result = try {
            compile(filename, code)
        } catch (e: Exception) {
            return EvalResult(null, listOf(e.stackTraceToString()), false)
        }
        writeFiles(result)
        val renderer = createMessageRenderer()
        val messages = messageCollector.list().map { renderer.render(it) }
        if (messageCollector.hasErrors()) {
            return EvalResult(null, messages, false)
        }
        result.forEach(classLoader::add)
        val main = result.find { it.className == filename }!!
        val clazz = classLoader.loadClass(main.className)
        // Expose the live resolved environment to JIT-eval for the duration of this run:
        // `(eval '(expr))` executed inside __main forks `context` to resolve user
        // functions and links against their compiled classes in `classLoader`. Cleared
        // afterwards so it can't leak into a later, unrelated run.
        JitEnvRegistry.install(JitEnv(context, classLoader, context.getSpace()))
        try {
            val method = clazz.getMethod(FunctionRewriter.MAIN)
            return EvalResult(method.invoke(null), messages, true)
        } catch (_: NoSuchMethodException) {
        } catch (e: InvocationTargetException) {
            // A top-level `(Error …)` ends the program it appears in, and here that program is
            // one REPL line: the error IS this line's result, exactly as the reference REPL
            // prints it, and the next line is still accepted. Anything else keeps propagating
            // wrapped, as it did before this arm existed.
            val error = (e.targetException as? MettaError) ?: throw e
            return EvalResult(error.error, messages, true)
        } finally {
            JitEnvRegistry.clear()
        }
        return EvalResult(null, messages, true)
    }

    private fun writeFiles(result: List<CompilationResult>) =
        result.forEach {
            File("/tmp/metta/${it.className}.class").writeBytes(it.bytecode)
        }

    private fun compile(filename: String, code: String): List<CompilationResult> {
        val parser = createParserFacade()
        val rewriter = CompositeRewriter()
        rewriter.add {
            FunctionRewriter(
                messageCollector, context.getSpace(),
                isReducibleName = { context.resolve(it) != null },
                inertParamsOf = { context.resolve(it)?.jvmMethod?.inertAtomParams.orEmpty() },
            )
        }
        rewriter.add { LetRewriter() }
        rewriter.add { LambdaRewriter(messageCollector) }
        val parsed = parser.parse(Source(filename, code), messageCollector)
        val result = try {
            rewriter.rewrite(parsed).let { context.resolve(it) }
        } catch (_: RewriteException) {
            return listOf()
        }
        result.let {
            if (messageCollector.list().isNotEmpty()) return listOf()
            val emitter = Emitter()
            return emitter.emit(it)
        }
    }

    private fun createFilename(): String = "Line_${++counter}"

    private fun createParserFacade(): ParserFacade = AntlrParserFacadeImpl()

    private fun createMessageRenderer(): MessageRenderer = DefaultMessageRenderer()
}