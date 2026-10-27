package net.singularity.jetta.compiler.storage

import net.singularity.jetta.compiler.frontend.ir.Atom
import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.compiler.frontend.ir.Grounded
import net.singularity.jetta.compiler.frontend.ir.Symbol
import net.singularity.jetta.compiler.frontend.ir.Variable
import java.security.MessageDigest

/**
 * A content fingerprint of a module's space, baked into the compiled program and written to
 * its manifest at compile time. `JettaProgram.init` compares the two and fails loudly on
 * missing, stale or edited artifacts instead of running against the wrong space.
 */
object SpaceDigest {
    data class Fingerprint(val atomCount: Int, val contentHash: String)

    fun of(atoms: List<Expression>): Fingerprint {
        // Sorted, so reordering facts is not a mismatch; the rendering ignores type/id.
        val canon = atoms.map { canonical(it) }.sorted().joinToString("\n")
        val bytes = MessageDigest.getInstance("SHA-256").digest(canon.toByteArray(Charsets.UTF_8))
        return Fingerprint(atoms.size, bytes.joinToString("") { "%02x".format(it) }.take(16))
    }

    private fun canonical(atom: Atom): String = when (atom) {
        is Expression -> atom.atoms.joinToString(" ", "(", ")") { canonical(it) }
        is Symbol -> atom.name
        is Grounded<*> -> "#${atom.value}"      // distinguish a grounded value from a same-named symbol
        is Variable -> "\$${atom.name}"
        else -> atom.toString()
    }
}
