import unittest

from benchmark import Instruction, MISMATCH_EXAMPLE_LIMIT, compare_outputs, validate_repeat


class BenchmarkComparisonTests(unittest.TestCase):
    def test_reports_operand_and_mnemonic_differences(self):
        rust = [
            Instruction(0x100, b"abcd", "ADD", "w0, w0, #1"),
            Instruction(0x104, b"efgh", "sub", "w0, w0, #0x1"),
            Instruction(0x108, b"ijkl", "ret", ""),
        ]
        ghidra = [
            Instruction(0x100, b"abcd", "add", "W0,W0,#1"),
            Instruction(0x104, b"efgh", "sub", "w0, w0, #1"),
            Instruction(0x108, b"ijkl", "retaa", ""),
        ]
        report = compare_outputs(rust, ghidra)
        self.assertEqual(report["address_matches"], 3)
        self.assertEqual(report["byte_matches"], 3)
        self.assertEqual(report["mnemonic_matches"], 2)
        self.assertEqual(report["assembly_matches"], 1)
        self.assertEqual(report["assembly_mismatches"], 2)
        self.assertEqual(report["examples"][0], {
            "address": "0x104",
            "bytes": "65666768",
            "rust": "sub w0, w0, #0x1",
            "ghidra": "sub w0, w0, #1",
        })

    def test_keeps_all_mismatch_counts_with_bounded_examples(self):
        count = MISMATCH_EXAMPLE_LIMIT + 1
        rust = [Instruction(index * 4, b"abcd", "ret", "") for index in range(count)]
        ghidra = [Instruction(index * 4, b"efgh", "nop", "") for index in range(count)]
        report = compare_outputs(rust, ghidra)
        self.assertEqual(report["byte_mismatches"], count)
        self.assertEqual(report["mnemonic_mismatches"], count)
        self.assertEqual(report["assembly_mismatches"], count)
        self.assertEqual(len(report["examples"]), MISMATCH_EXAMPLE_LIMIT)

    def test_rejects_different_output_in_repeated_runs(self):
        initial = [Instruction(0x100, b"abcd", "add", "w0, w0, #1")]
        repeated = [Instruction(0x100, b"abcd", "add", "w0, w0, #2")]
        with self.assertRaisesRegex(ValueError, r"Rust.*0x100.*repeated run"):
            validate_repeat("Rust", repeated, initial)
