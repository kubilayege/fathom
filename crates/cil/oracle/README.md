# Reference reader for fathom-cil tests

`Oracle` prints an assembly with .NET's own System.Reflection.Metadata, in the
same text form as `fathom_cil::dump` (`cargo run -p fathom-cil --example cildump FILE`).
Equal output means both readers decoded the same tables, heaps, signatures,
member lists, lookups, method bodies, exception clauses and IL instructions.
It is a test tool only; Fathom never runs .NET.

- `regenerate-fixture.sh` rebuilds `tests/fixture/Fixture.dll` from
  `Fixture.cs` and writes `Fixture.expected.txt` with this oracle. `cargo test`
  compares against that file without needing .NET.
- `compare-corpus.sh WORKDIR FOLDER...` compares the two readers on every
  `.dll`, `.exe`, `.winmd` and `.netmodule` under the folders.

Both need the .NET 10 SDK.

## Last corpus run (2026-11-29)

21,948 files from Unity 6000.0.68f1 and 2022.3.62f3, the .NET 10 SDK and Mono:
21,865 managed assemblies and 83 native PE files. Every dump was identical,
about 316 million lines in total, including 243 million IL instruction lines.
The only signature both readers reject is a `StandAloneSig` whose blob is a
field signature, which System.Reflection.Metadata does not decode either.

On 5,000 mutated assemblies (byte flips, overwritten words, truncation) the
reader returned errors without panics or hangs.
