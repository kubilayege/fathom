// Linear ARM64 disassembly benchmark for a selected executable section.
import ghidra.app.script.GhidraScript;
import ghidra.app.util.PseudoDisassembler;
import ghidra.app.util.PseudoInstruction;
import ghidra.program.model.address.Address;
import ghidra.program.model.mem.MemoryBlock;
import java.util.HexFormat;

public class DumpSection extends GhidraScript {
    @Override
    public void run() throws Exception {
        String[] arguments = getScriptArgs();
        String section = arguments[0];
        long expectedStart = Long.parseUnsignedLong(arguments[1], 16);
        long size = Long.parseLong(arguments[2]);
        MemoryBlock block = currentProgram.getMemory().getBlock(section);
        if (block == null || !block.isExecute() || block.getStart().getOffset() != expectedStart ||
            size <= 0 || size % 4 != 0 || block.getSize() < size) {
            throw new IllegalArgumentException("Ghidra did not map the requested executable " + section + " range");
        }

        PseudoDisassembler disassembler = new PseudoDisassembler(currentProgram);
        HexFormat hex = HexFormat.of();
        StringBuilder rows = new StringBuilder();
        for (long offset = 0; offset < size; offset += 4) {
            monitor.checkCancelled();
            Address address = block.getStart().add(offset);
            PseudoInstruction instruction = disassembler.disassemble(address);
            if (instruction == null || instruction.getLength() != 4) {
                throw new IllegalArgumentException("Unable to decode ARM64 at " + address);
            }

            rows.append("INSN\t").append(Long.toHexString(address.getOffset()))
                .append('\t').append(hex.formatHex(instruction.getBytes()))
                .append('\t').append(instruction.getMnemonicString()).append('\t');
            for (int i = 0; i < instruction.getNumOperands(); i++) {
                if (i > 0) {
                    rows.append(", ");
                }
                rows.append(instruction.getDefaultOperandRepresentation(i));
            }
            rows.append('\n');
            if (rows.length() >= 65536) {
                System.out.print(rows);
                rows.setLength(0);
            }
        }
        System.out.print(rows);
    }
}
