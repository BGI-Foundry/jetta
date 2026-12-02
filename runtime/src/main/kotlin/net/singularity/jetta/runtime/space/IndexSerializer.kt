package net.singularity.jetta.runtime.space

import net.singularity.jetta.compiler.frontend.ir.Expression
import net.singularity.jetta.runtime.space.atoms.SAtom
import net.singularity.jetta.runtime.space.atoms.SExpression
import net.singularity.jetta.runtime.space.atoms.toAtom
import net.singularity.jetta.runtime.space.atoms.toSAtom
import java.nio.file.Files
import java.nio.file.Path
import java.util.UUID

/**
 * Serializes and deserializes individual index files using packed format.
 */
object IndexSerializer {
    private val MAGIC = byteArrayOf('J'.code.toByte(), 'T'.code.toByte(), 'S'.code.toByte(), 'I'.code.toByte())
    /** 3: each match carries its space-variable substitutions. 2 (without them) is still read. */
    private const val VERSION: Byte = 3
    private const val VERSION_WITHOUT_SUBSTITUTIONS: Byte = 2

    /** On-disk sentinel for a match slot that binds no store position (see [PackedMatch]). */
    private const val UNBOUND_STORE_INDEX = -1

    /**
     * Serialize an indexer to a file using packed format.
     *
     * Format:
     * - Magic number (4 bytes): "JTSI"
     * - Version (1 byte): 0x03
     * - Space ID (16 bytes): UUID
     * - Index ID (String)
     * - Pattern (SExpression)
     * - Variable Schema (variable count + names)
     * - Packed Matches (match count + packed bindings)
     * - Space-variable substitutions, per match (count + name/SAtom pairs): a stored fact's own
     *   variables bound by the pattern, `(foo $y $y)` queried by `(foo baz $z)` giving `$y := baz`
     */
    fun serialize(
        indexer: IndexerImpl,
        spaceId: UUID,
        indexId: String,
        outputPath: Path
    ) {
        val writer = BinaryWriter()

        MAGIC.forEach { writer.writeByte(it) }
        writer.writeByte(VERSION)

        writer.writeLong(spaceId.mostSignificantBits)
        writer.writeLong(spaceId.leastSignificantBits)

        writer.writeString(indexId)

        val sPattern = indexer.pattern.toSAtom() as SExpression
        SAtomSerializer.write(writer, sPattern)

        val packedIndex = indexer.getPackedIndex()

        writeVariableSchema(writer, packedIndex.schema)

        writePackedMatches(writer, packedIndex)

        writeSpaceVarSubstitutions(writer, packedIndex)

        Files.write(outputPath, writer.toByteArray())
    }

    /**
     * Deserialize an indexer from a file.
     */
    fun deserialize(inputPath: Path, expectedSpaceId: UUID): IndexerImpl =
        deserialize(Files.readAllBytes(inputPath), expectedSpaceId)

    /**
     * Deserialize an indexer from bytes already read — from a file, or from a resource inside the
     * compiler's jar (see [net.singularity.jetta.runtime.space.ArtifactSource]).
     */
    fun deserialize(bytes: ByteArray, expectedSpaceId: UUID): IndexerImpl {
        val reader = BinaryReader(bytes)

        val magic = ByteArray(4) { reader.readByte() }
        if (!magic.contentEquals(MAGIC)) {
            throw IllegalArgumentException("Invalid magic number. Not a Jetta Index file.")
        }

        val version = reader.readByte()
        if (version != VERSION && version != VERSION_WITHOUT_SUBSTITUTIONS) {
            throw IllegalArgumentException("Unsupported index version: $version. Expected: $VERSION")
        }

        val mostSigBits = reader.readLong()
        val leastSigBits = reader.readLong()
        val spaceId = UUID(mostSigBits, leastSigBits)

        if (spaceId != expectedSpaceId) {
            throw IllegalArgumentException("Space ID mismatch. Expected: $expectedSpaceId, got: $spaceId")
        }

        // Read index ID (for validation/logging)
        val indexId = reader.readString()

        val sPattern = SAtomSerializer.read(reader) as SExpression
        val pattern = sPattern.toAtom() as Expression

        val indexer = IndexerImpl(pattern)

        val schema = readVariableSchema(reader)

        val matches = readPackedMatches(reader, schema)

        // Restore packed index into indexer
        val packedMatchesField = IndexerImpl::class.java.getDeclaredField("packedMatches")
        packedMatchesField.isAccessible = true
        @Suppress("UNCHECKED_CAST")
        val packedMatchesList = packedMatchesField.get(indexer) as MutableList<PackedMatch>
        packedMatchesList.clear()
        packedMatchesList.addAll(matches)

        // Without them a match against a fact holding variables resolved to the fact's variable,
        // `$y`, where the live index answers what the pattern bound it to.
        if (version == VERSION) {
            val substitutionsField = IndexerImpl::class.java.getDeclaredField("spaceVarSubstitutions")
            substitutionsField.isAccessible = true
            @Suppress("UNCHECKED_CAST")
            val substitutions = substitutionsField.get(indexer) as MutableList<Map<String, SAtom>>
            substitutions.clear()
            substitutions.addAll(readSpaceVarSubstitutions(reader, matches.size))
        }

        return indexer
    }

    private fun writeVariableSchema(writer: BinaryWriter, schema: VariableSchema) {
        writer.writeInt(schema.size())
        schema.variableNames.forEach { name ->
            writer.writeString(name)
        }
    }

    private fun readVariableSchema(reader: BinaryReader): VariableSchema {
        val count = reader.readInt()
        val names = List(count) { reader.readString() }
        return VariableSchema(names)
    }

    private fun writePackedMatches(writer: BinaryWriter, packedIndex: PackedIndex) {
        writer.writeInt(packedIndex.size())

        for (i in 0 until packedIndex.size()) {
            val match = packedIndex.getMatch(i)

            for (varIndex in 0 until match.size()) {
                val binding = match.getBinding(varIndex)

                if (binding == null) {
                    // An unbound slot (see PackedMatch): sentinel index plus a zero-length path.
                    writer.writeInt(UNBOUND_STORE_INDEX)
                    writer.writeInt(0)
                    continue
                }

                writer.writeInt(binding.storeIndex)

                writer.writeInt(binding.atomPath.size)
                binding.atomPath.forEach { pathElement ->
                    writer.writeInt(pathElement)
                }
            }
        }
    }

    private fun writeSpaceVarSubstitutions(writer: BinaryWriter, packedIndex: PackedIndex) {
        for (i in 0 until packedIndex.size()) {
            val subs = packedIndex.getSpaceVarSubstitutions(i)
            writer.writeInt(subs.size)
            subs.forEach { (name, atom) ->
                writer.writeString(name)
                SAtomSerializer.write(writer, atom)
            }
        }
    }

    private fun readSpaceVarSubstitutions(reader: BinaryReader, matchCount: Int): List<Map<String, SAtom>> =
        List(matchCount) {
            val count = reader.readInt()
            buildMap(count) { repeat(count) { put(reader.readString(), SAtomSerializer.read(reader)) } }
        }

    private fun readPackedMatches(reader: BinaryReader, schema: VariableSchema): List<PackedMatch> {
        val matchCount = reader.readInt()

        return List(matchCount) {
            val bindings = Array<PackedBinding?>(schema.size()) {
                val storeIndex = reader.readInt()

                val pathLength = reader.readInt()
                val atomPath = IntArray(pathLength) { reader.readInt() }

                if (storeIndex == UNBOUND_STORE_INDEX) null else PackedBinding(storeIndex, atomPath)
            }

            PackedMatch(bindings)
        }
    }
}