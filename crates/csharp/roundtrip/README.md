# Behaviour tests for fathom-csharp

The C# backend is tested the way ILSpy tests its decompiler: the decompiled
code must compile with Roslyn and do what the original did.

- `roundtrip.sh TESTS_DIR WORK_DIR` compiles each `*.cs` program, runs it,
  decompiles the binary, compiles the C# Fathom wrote, runs that, and compares
  the two outputs. `OPTIMIZE=-` tests debug builds.
- `library.sh LIBRARY.dll TEST.cs WORK_DIR` decompiles and recompiles a whole
  library, then runs one test program against the original and against the
  recompiled library and compares what they print.

Both need the .NET 10 SDK. `cargo test` only checks snapshots (`../tests`).

## Last run (2026-11-29)

**ILSpy's correctness tests** (`ICSharpCode.Decompiler.Tests/TestCases/Correctness`
at tag v11.2, MIT; the 33 `.cs` programs that build on .NET 10): all 33 print
exactly what the original prints, with optimised and with debug builds. `Async`
passes since async methods are written with `await` again: its stack traces
name the methods, not their state machines.

`ExpressionTrees` passes since member handles (`ldtoken` of a field or
method, which C# writes only inside expression trees) are found by
reflection; the trees are still written as the `Expression` calls they
compile to, not as lambdas.

**Newtonsoft.Json 13** from the Unity 6000.0 editor: 4,037 method bodies,
2 unsupported. The 111,746 lines of C# compile with no errors, and
`library/NewtonsoftJsonTest.cs` (serialisation with settings and converters,
deserialisation, LINQ to JSON, XML conversion, error messages) prints the same
45 lines against the recompiled library as against the original.

**ICSharpCode.Decompiler 11.2** (ILSpy's engine, NuGet, netstandard2.0): 15,590
method bodies, 4 unsupported. The 266,671 lines of C# compile with no errors, and
`library/ILSpyTest.cs` has the recompiled decompiler decompile its own test
program in full (lambdas, iterators, async, switch expressions) and 60
System.Linq types (as line counts and hashes): 128 lines, the same as the
original decompiler prints.

**Structured control flow** (Ramsey's dominator-tree translation, then
cleanup into `while (c)`, guard clauses and switch `break`s, then `foreach`,
`using` and `lock` where the compiler's try/finally shapes are found) keeps
every result above. Bodies with a region left in the goto form because it is irreducible:
0.33% in .NET 10 and 0.10% in Unity; most are compiler state machines, which
the async/iterator transforms will rebuild.

**Fathom's own tests** (`tests/`): `UnsafeAndFilters.cs` (exception
filters, function pointers, managed pointer arithmetic, unaligned access,
constant data as spans, `fixed`), `FixedPatterns.cs` (every shape Roslyn
gives `fixed`: arrays, strings, spans, fields, nesting, early exits, loops,
try/finally; a compacting GC runs while pinned and the test checks the target
did not move) and `Constructors.cs` (field initializers that run before a
base constructor which calls a virtual method, initializer arguments with
`??`, `?:`, throw and switch expressions, `out` variables, object,
collection, index and array initializers, `x++` on static fields, closures
over constructor parameters) and `Lambdas.cs` (static lambdas behind
cached delegates, closures over locals and parameters, per-iteration
captures in loops, captures changed after the lambda is made, nested and
curried lambdas, `this` captures, generic closures, recursive lambdas,
closures three levels deep, captured parameters changed later) pass with
optimised and with debug builds. Captured variables come out as plain locals
and parameters; closure classes and lambda methods nothing refers to any more
are left out of the output (Newtonsoft.Json keeps 7 of its 78 closure
classes, where a closure flows through a conditional expression).
`Finalizers.cs` (destructors, early returns out of them), `OutGuard.cs`
(`out` variables declared where they are first passed, parameters named
`throwInst` and `returnValue`), `ExplicitStructCalls.cs` (struct enumerators
with an explicit `Dispose`, explicit interface methods called in place) and
`PrimaryConstructors.cs` (parameters that initialize fields before the base
constructor runs), `Loops.cs` (for loops with break, continue and other
steps, foreach over arrays and strings, compound assignments) and
`Iterators.cs` (yield return and yield break from instance, static, generic
and non-generic iterators, enumerated twice), `IteratorFinally.cs` (yields
inside try/finally, using and foreach, nested tries, yield break from inside
them, disposing an iterator halfway, struct iterators; neither
Newtonsoft.Json nor ICSharpCode.Decompiler keeps an iterator state machine)
`LocalFunctions.cs` (local functions capturing nothing, locals
in a struct closure, loop-body variables, `this`, used as delegates,
recursive, generic, async and iterator ones; all written back inside their
methods), `Expressions.cs` (expression trees over fields, captured
variables, properties, methods and constructors), `StringSwitch.cs`
(switches on strings
compiled to length, character or hash decision trees, shared and break-only
sections beside a default, `case null`, switches in loops),
`AsyncLambdas.cs` (async lambdas capturing locals, parameters and `this`,
async and iterator local functions, generic ones) and `AsyncMethods.cs` (await
with ConfigureAwait, in loops, try/catch/finally and using; generic, ValueTask
and async void methods) and `Properties.cs` (auto-properties with
initializers, private setters, get-only ones set in constructors, static and
struct ones) and `FoldOrder.cs` (a value computed before the statement that
uses it, written into that statement only where what C# evaluates first
cannot see the difference: an array and index it changes by reference, a
field it replaces before a member store or call through it, a property read
before it as an argument, an array filled in a `try` whose element throws)
pass too.

**Coverage on larger sets** (`cargo run --release -p fathom-csharp --example
csstats LIST`): method bodies written without an `unsupported` marker are
99.92% of the .NET 10 shared framework (129,000 bodies) and 99.96% of the
Unity editor and engine assemblies (498,534). What is left is mostly stack
slots of a value type the importer could not name, a few pinned regions with
more than one entry, exception filters that read `this`, and constructor
prologues that do work C# cannot place before a base call. These sets are
not recompiled; their framework types clash with the real ones.
