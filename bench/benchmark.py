#!/usr/bin/env python3
import argparse
from dataclasses import dataclass
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import statistics
import subprocess
import tempfile
import time


SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
SECTION = "__TEXT,__text"
FIXTURES = {"small": 24, "large": 6000}
ELF_SAMPLE_BYTES = 512 * 1024
MAX_BINARY_BYTES = 512 * 1024 * 1024
LLVM_INSTRUCTION = re.compile(r"^\s*([\da-f]+):\s+([\da-f]{8})\s+(\S+)(?:\s+(.*))?$", re.I)
ELF_FORMAT = re.compile(r"\bfile format elf64-littleaarch64$", re.M)
ELF_LOAD_ADDRESS = re.compile(r"^[ \t]*LOAD[ \t]+off[ \t]+0x[\da-f]+[ \t]+vaddr[ \t]+0x([\da-f]+)", re.I | re.M)
MISMATCH_EXAMPLE_LIMIT = 12


@dataclass(frozen=True)
class Instruction:
    address: int
    data: bytes
    mnemonic: str
    operands: str

    @property
    def assembly(self):
        return f"{self.mnemonic} {self.operands}".rstrip()


def run(command):
    result = subprocess.run(command, capture_output=True)
    if result.returncode:
        details = (result.stderr or result.stdout).decode(errors="replace")
        raise RuntimeError(f"{command[0]} exited {result.returncode}\n{details}")
    return result.stdout.decode()


def fixture_source(functions):
    yield "#include <stdint.h>\n"
    for index in range(functions):
        yield f"""__attribute__((used, noinline))
uint32_t mix_{index}(uint32_t value, uint32_t count) {{
    uint32_t result = value ^ ({index}u * 17u + 0xa53u);
    for (uint32_t i = 0; i < (count & 15u); i++) {{
        result = (result << 3) ^ (result >> 5) ^ (value + i * 0x9e3779b9u);
    }}
    return result ^ (count * 13u + {index}u);
}}
"""
    yield "int main(int argc, char **argv) { return (int)(mix_0(argc, 4) & 255u); }\n"


def build_fixture(directory, name, functions, clang):
    source = directory / f"{name}.c"
    source.write_text("".join(fixture_source(functions)))
    binary = directory / name
    run([clang, "-arch", "arm64", "-O2", source, "-o", binary])
    return binary


def rust_records(output):
    for index, line in enumerate(output.splitlines()):
        record = json.loads(line)
        if record["offset"] != index * 4 or not isinstance(record["operands"], str):
            raise ValueError(f"invalid disassembly row: {record}")
        yield Instruction(record["address"], bytes.fromhex(record["bytes"]),
                          record["mnemonic"], record["operands"])


def llvm_records(output):
    for line in output.splitlines():
        match = LLVM_INSTRUCTION.match(line)
        if match:
            address, word, mnemonic, operands = match.groups()
            yield Instruction(int(address, 16), int(word, 16).to_bytes(4, "little"),
                              mnemonic, (operands or "").rstrip())


def ghidra_records(output):
    for line in output.splitlines():
        if line.startswith("INSN\t"):
            _, address, data, mnemonic, operands = line.split("\t", 4)
            yield Instruction(int(address, 16), bytes.fromhex(data), mnemonic, operands)


def validate(records, start, size, llvm=None):
    if len(records) * 4 != size or not records:
        raise ValueError(f"instruction count {len(records)} does not cover {size} bytes")
    for index, record in enumerate(records):
        expected = start + 4 * index
        if record.address != expected or len(record.data) != 4:
            raise ValueError(f"invalid coverage at {expected:#x}: {record}")
        if record.mnemonic.strip().lower() in ("", "<unknown>", ".byte", ".word", ".inst"):
            raise ValueError(f"undecoded instruction at {expected:#x}: {record}")
        if llvm is not None and record.data != llvm[index].data:
            raise ValueError(f"instruction bytes differ from LLVM at {expected:#x}")


def validate_repeat(tool, records, expected_records):
    if len(records) != len(expected_records):
        raise ValueError(f"{tool} produced a different instruction count on a repeated run")
    for record, expected in zip(records, expected_records):
        if record != expected:
            raise ValueError(f"{tool} produced a different instruction at {expected.address:#x} "
                             f"on a repeated run: {expected.assembly!r} then {record.assembly!r}")


def compare_outputs(rust_instructions, ghidra_instructions):
    if len(rust_instructions) != len(ghidra_instructions):
        raise ValueError("Rust and Ghidra returned different instruction counts")
    address_matches = byte_matches = mnemonic_matches = assembly_matches = 0
    examples = []
    for rust, ghidra in zip(rust_instructions, ghidra_instructions):
        same_address = rust.address == ghidra.address
        same_bytes = rust.data == ghidra.data
        same_mnemonic = rust.mnemonic.strip().lower() == ghidra.mnemonic.strip().lower()
        # Ignore case and whitespace. Aliases and numeric spelling remain visible as differences.
        same_assembly = same_mnemonic and ("".join(rust.operands.split()).lower()
                                           == "".join(ghidra.operands.split()).lower())
        address_matches += same_address
        byte_matches += same_bytes
        mnemonic_matches += same_mnemonic
        assembly_matches += same_assembly
        if not all((same_address, same_bytes, same_assembly)) and len(examples) < MISMATCH_EXAMPLE_LIMIT:
            examples.append({
                "address": f"{rust.address:#x}",
                "bytes": rust.data.hex(),
                "rust": rust.assembly,
                "ghidra": ghidra.assembly,
            })

    count = len(rust_instructions)
    return {
        "address_matches": address_matches,
        "address_mismatches": count - address_matches,
        "byte_matches": byte_matches,
        "byte_mismatches": count - byte_matches,
        "mnemonic_matches": mnemonic_matches,
        "mnemonic_mismatches": count - mnemonic_matches,
        "assembly_matches": assembly_matches,
        "assembly_mismatches": count - assembly_matches,
        "examples": examples,
    }


def timing_summary(samples):
    return {"median_ms": statistics.median(samples),
            "p95_ms": sorted(samples)[math.ceil(0.95 * len(samples)) - 1],
            "samples_ms": samples}


def sha256_file(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def benchmark_fixture(binary, args, tools, workspace, *, elf=False):
    selector = ".text" if elf else SECTION
    section = ".text" if elf else "__text"
    headers_command = [tools["llvm"], "--section-headers", f"--section={section}"]
    if elf:
        headers_command.append("--private-headers")
    headers = run([*headers_command, binary])
    if elf and not ELF_FORMAT.search(headers):
        raise ValueError("Choose a 64-bit little-endian ARM64 ELF library.")
    section_pattern = rf"^[ \t]*\d+[ \t]+{re.escape(section)}[ \t]+([\da-f]+)[ \t]+([\da-f]+)[ \t]+[^\n]*\bTEXT\b"
    sections = re.findall(section_pattern, headers, re.I | re.M)
    if len(sections) != 1:
        raise ValueError(f"Expected exactly one executable {section} section in {binary.name}.")
    total_size, start = (int(value, 16) for value in sections[0])
    if total_size == 0 or total_size % 4 or start % 4:
        raise ValueError(f"The {section} section does not contain an aligned ARM64 code range.")
    size = min(total_size, ELF_SAMPLE_BYTES) if elf else total_size

    llvm_command = [tools["llvm"], "--disassemble", "--disassemble-zeroes", f"--section={section}"]
    rust_command = [args.inspector, "disasm", binary, selector]
    if size < total_size:
        llvm_command.extend([f"--start-address={start:#x}", f"--stop-address={start + size:#x}"])
        rust_command.extend(["--max-bytes", str(size)])
    commands = {
        "llvm": ([*llvm_command, binary], llvm_records),
        "rust": (rust_command, rust_records),
    }
    if args.ghidra:
        loader = []
        if elf:
            load_addresses = ELF_LOAD_ADDRESS.findall(headers)
            if not load_addresses:
                raise ValueError("The ELF library has no loadable segments.")
            image_base = min(int(address, 16) for address in load_addresses)
            loader = ["-loader", "ElfLoader", "-loader-imagebase", f"{image_base:x}",
                      "-loader-applyRelocations", "false", "-loader-loadLibraries", "false"]
        commands["ghidra"] = (
            [args.ghidra, workspace, "ghidra-bench", "-import", binary, *loader,
             "-readOnly", "-noanalysis", "-scriptPath", SCRIPT_DIR, "-log", workspace / "headless.log",
             "-scriptlog", workspace / "ghidra-script.log", "-postScript", "DumpSection.java", section,
             f"{start:x}", str(size)],
            ghidra_records,
        )

    warmup = {}
    for name, (command, parser) in commands.items():
        records = list(parser(run(command)))
        validate(records, start, size, warmup.get("llvm"))
        warmup[name] = records

    samples = {name: [] for name in commands}
    for index in range(max(args.samples, args.ghidra_samples if args.ghidra else 0)):
        order = ["rust", "llvm"] if index % 2 == 0 else ["llvm", "rust"]
        if args.ghidra:
            order.append("ghidra")
        for name in order:
            count = args.ghidra_samples if name == "ghidra" else args.samples
            if index >= count:
                continue
            command, parser = commands[name]
            started = time.perf_counter_ns()
            output = run(command)
            samples[name].append((time.perf_counter_ns() - started) / 1e6)
            records = list(parser(output))
            validate(records, start, size, warmup["llvm"])
            validate_repeat(name, records, warmup[name])

    result = {
        "file_bytes": binary.stat().st_size,
        "sha256": sha256_file(binary),
        "section": section,
        "section_bytes": size,
        "section_total_bytes": total_size,
        "instructions": len(warmup["llvm"]),
        "timings": {name: timing_summary(times) for name, times in samples.items()},
    }
    if args.ghidra:
        result["comparison"] = compare_outputs(warmup["rust"], warmup["ghidra"])
    return result


def rustc_version():
    rustc = shutil.which("rustc")
    if rustc:
        try:
            return run([rustc, "--version"]).strip()
        except RuntimeError:
            pass
    return None


def main():
    parser = argparse.ArgumentParser(description="Benchmark ARM64 Mach-O or ELF section disassembly")
    parser.add_argument("--inspector", type=Path, default=ROOT / "target/release/binary-inspector")
    parser.add_argument("--samples", type=int, default=21, help="fresh processes per fixture and CLI")
    parser.add_argument("--ghidra", type=Path, help="optional path to Ghidra's support/analyzeHeadless")
    parser.add_argument("--ghidra-samples", type=int, default=7, help="headless launches per fixture")
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--fixture", choices=FIXTURES, help="run one fixture (default: both)")
    inputs.add_argument("--binary", type=Path, help="benchmark up to 512 KiB of an ARM64 ELF .text section")
    parser.add_argument("--output", type=Path, help="save timings and disassembly comparison as JSON")
    args = parser.parse_args()
    if args.samples < 1 or args.ghidra_samples < 1:
        parser.error("sample counts must be positive")
    args.inspector = args.inspector.resolve()
    if not args.inspector.is_file():
        parser.error(f"release binary not found at {args.inspector}; run cargo build --release")
    if args.ghidra:
        args.ghidra = args.ghidra.resolve()
        if not args.ghidra.is_file():
            parser.error(f"Ghidra headless launcher not found at {args.ghidra}")
    if args.binary:
        args.binary = args.binary.resolve()
        if not args.binary.is_file() or args.binary.stat().st_size > MAX_BINARY_BYTES:
            parser.error("--binary must point to a regular ELF file up to 512 MiB")

    tools = {"llvm": run(["xcrun", "-f", "llvm-objdump"]).strip(),
             "clang": run(["xcrun", "-f", "clang"]).strip()}
    results = {
        "environment": {
            "os": f"macOS {platform.mac_ver()[0]}",
            "cpu": run(["sysctl", "-n", "machdep.cpu.brand_string"]).strip(),
            "logical_cpus": int(run(["sysctl", "-n", "hw.logicalcpu"])),
            "memory_bytes": int(run(["sysctl", "-n", "hw.memsize"])),
            "rustc": rustc_version(),
            "clang": run([tools["clang"], "--version"]).splitlines()[0],
            "llvm": run([tools["llvm"], "--version"]).splitlines()[0],
            "python": platform.python_version(),
            "inspector_sha256": hashlib.sha256(args.inspector.read_bytes()).hexdigest(),
        },
        "fixtures": {},
    }
    if args.ghidra:
        properties = args.ghidra.parent.parent / "Ghidra" / "application.properties"
        results["environment"]["ghidra"] = next(
            line.split("=", 1)[1] for line in properties.read_text().splitlines()
            if line.startswith("application.version="))
        if "JAVA_HOME" in os.environ:
            results["environment"]["java_home_jdk"] = run(
                [Path(os.environ["JAVA_HOME"]) / "bin/java", "--version"]
            ).splitlines()[0]

    with tempfile.TemporaryDirectory(prefix="binary-inspector-bench-") as temp:
        workspace = Path(temp)
        if args.binary:
            binaries = [(args.binary.name, args.binary)]
        else:
            binaries = [(name, build_fixture(workspace, name, functions, tools["clang"]))
                        for name, functions in FIXTURES.items() if args.fixture in (None, name)]
        for name, binary in binaries:
            record = benchmark_fixture(binary, args, tools, workspace, elf=bool(args.binary))
            results["fixtures"][name] = record
            print(f"{name} | {record['section']} | {record['instructions']:,} instructions"
                  f" | {record['section_bytes']:,} of {record['section_total_bytes']:,} bytes")
            for tool, timing in record["timings"].items():
                print(f"  {tool:6} median {timing['median_ms']:9.3f} ms  p95 {timing['p95_ms']:9.3f} ms "
                      f" ({len(timing['samples_ms'])} launches)", flush=True)
            if args.ghidra:
                comparison = record["comparison"]
                print(f"  Rust vs Ghidra | addresses {comparison['address_matches']:,}"
                      f" | raw bytes {comparison['byte_matches']:,}"
                      f" | mnemonics {comparison['mnemonic_matches']:,}"
                      f" | assembly {comparison['assembly_matches']:,} matching"
                      " (ignoring case and whitespace)", flush=True)

    if args.output:
        args.output.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
