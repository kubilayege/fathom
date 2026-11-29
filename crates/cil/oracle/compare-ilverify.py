#!/usr/bin/env python3
"""Compares the methods fathom-cil's importer rejects with ILVerify's errors.

  compare-ilverify.py OURS ILVERIFY

OURS is the FAILURES file of `cilimport LIST FAILURES`; ILVERIFY is the output
of `ilverify/IlVerifyOracle LIST OUT REFERENCE_FOLDER...` for the same LIST.
Only ILVerify codes that describe stack and control-flow structure are
compared; type and access errors need a full type universe the importer does
not have yet.
"""
import collections, sys

STRUCTURAL = {
    "StackUnderflow", "PathStackDepth", "MethodFallthrough", "BadJumpTarget", "UnknownOpcode",
    "ReturnMissing", "MethodEnd", "BadBranch", "UnrecognizedLocalNumber",
    "UnrecognizedArgumentNumber", "StackOverflow", "CodeSizeZero",
}

ours = {}
for line in open(sys.argv[1]):
    if line.strip():
        path, token, error = line.rstrip("\n").split("\t", 2)
        if not error.startswith("computed"):
            ours[(path, token)] = error
ilverify, crashed = collections.defaultdict(set), set()
for line in open(sys.argv[2]):
    path, token, code = line.rstrip("\n").split("\t")
    if token == "-":
        crashed.add(path)
    else:
        ilverify[(path, token)].add(code)
rejected = set(ours)
flagged = {key for key, codes in ilverify.items() if codes & STRUCTURAL}
print(f"ILVerify could not load {len(crashed)} assemblies; their methods are not compared")
print(f"importer rejects {len(rejected)}, ILVerify flags {len(flagged)}, both {len(rejected & flagged)}")
print(f"importer rejects, ILVerify does not: {len(rejected - flagged)}")
print(f"ILVerify flags, importer accepts: {len(flagged - rejected)}")
for key in sorted(flagged - rejected)[:20]:
    print("  ", *key, ",".join(sorted(ilverify[key] & STRUCTURAL)))
for key in sorted(rejected - flagged)[:20]:
    print("  ", *key, ours[key])
