# Differential test of lifted code

Runs a lifted method and the ARM64 code it was lifted from on the same made-up inputs, and compares what they do: the managed methods they call and with which arguments, what they write to memory, what they return and the exception they raise.

The machine code runs in [Unicorn](https://www.unicorn-engine.org/), the IL in an interpreter of its own (`src/il.rs`). Calls to other methods are not followed. Both sides get the same made-up result.

```sh
python3 -m venv ~/.cache/fathom/difftest-venv
~/.cache/fathom/difftest-venv/bin/pip install unicorn
export UNICORN_LIB=$(find ~/.cache/fathom/difftest-venv -name 'libunicorn.*' | head -1)
cd tools/difftest && cargo build --release

target/release/difftest libil2cpp.so global-metadata.dat DLL_DIR Assembly-CSharp --jobs 8
target/release/difftest ... --only Type.Method --verbose   # one method, step by step
target/release/difftest ... --mutate                       # how many broken bodies it would notice
target/release/difftest ... --throw                        # exception handlers: each call throws in turn
target/release/difftest ... --recompiled NEW.dll           # the written C# instead of the lifted IL
target/release/difftest ... --recompiled NEW.dll --state-machines
```

`DLL_DIR` is the `lift/dll` folder `tools/corpus/run.sh` writes. `corpus.sh OUT_ROOT` runs the test on every game of such a run and writes `difftest.txt` beside each `lift` folder.

Each method is `same`, `thin`, `differs` or `unclear`. `thin` is `same` where the inputs reached less than half of the method's IL: nothing differed, but little was tried. `unclear` means that one side met something the test does not model, or that no input got far enough to compare. A `differs` is a bug in the lifter or in the test. `--seeds N` sets how many inputs each method gets at least (32 by default; with 4, five kinds of wrong code went unnoticed). A method with branches that have only gone one way gets up to `--more N` (256), and stops after 64 without a new one. The last line says how many inputs got far enough to compare, and how many methods had every branch go both ways. `--verbose` prints `{ran a/b ways c/d}` for each: instructions run, and ways taken out of its branches.

Inputs are small numbers, short lists and objects, new static fields for every input, and now and then a constant from the method itself or one next to it, NaN, infinity, or a 64-bit number an int does not hold. Three kinds of `differs` are neither:

- The order of a null check and a read or call that cannot be told apart in C#.
- A loop whose jump goes back to the method's first instruction. The test takes it for a call.
- A callee that always throws. The test makes it return, and the machine code after the call was never meant to run.

`--throw` tests exception handlers. It runs every method that has some with each of its calls throwing in turn instead of returning, on both sides: the machine code goes on at its landing pad, the IL at its clause. Handlers often call library code, so lift the libraries they use too (`UniTask`, `mscorlib`, `System.Core`, `UnityEngine.CoreModule`) and put them in `DLL_DIR`. One call throws per run, throws from outlined code are `unclear`, and generic methods are not run. With `--mutate` it breaks instructions of the handlers only.

`--recompiled` takes the assembly the C# compiler builds from Fathom's C#. The test finds each method again by its type, name and signature (lambdas and closures by what they were made for and in which order) and runs that body against the machine code. A method that is `same` as lifted IL and `differs` here went wrong while it was written as C#, or the compiler left out something nobody uses, such as an unused delegate.

`--state-machines` compares the state machines instead, since the compiler numbers their states anew. It creates both, calls `MoveNext` on each up to 12 times and compares what they do and yield on every call. Async methods run the same way: an awaiter that has not completed suspends, and the next call resumes there. It combines with `--mutate`.

The tool is a workspace of its own, so building Fathom does not need Unicorn.
