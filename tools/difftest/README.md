# Differential test of lifted code

Runs a lifted method and the ARM64 code it was lifted from on the same made-up inputs, and compares what they do: the managed methods they call and with which arguments, what they write to memory, what they return and the exception they raise.

The machine code runs in [Unicorn](https://www.unicorn-engine.org/), the IL in an interpreter of its own (`src/il.rs`). Calls to other methods are not followed. Both sides get the same made-up result.

```sh
python3 -m venv ~/.cache/fathom/difftest-venv
~/.cache/fathom/difftest-venv/bin/pip install unicorn
export UNICORN_LIB=$(find ~/.cache/fathom/difftest-venv -name 'libunicorn.*' | head -1)
cd tools/difftest && cargo build --release

target/release/difftest libil2cpp.so global-metadata.dat DLL_DIR Assembly-CSharp --seeds 4 --jobs 8
target/release/difftest ... --only Type.Method --verbose   # one method, step by step
target/release/difftest ... --mutate                       # how many broken bodies it would notice
```

`DLL_DIR` is the `lift/dll` folder `tools/corpus/run.sh` writes. `corpus.sh OUT_ROOT` runs the test on every game of such a run and writes `difftest.txt` beside each `lift` folder.

Each method is `same`, `differs` or `unclear`. `unclear` means that one side met something the test does not model, or that no input got far enough to compare. A `differs` is a bug in the lifter or in the test. Two kinds are neither:

- The order of a null check and a read or call that cannot be told apart in C#.
- A callee that always throws. The test makes it return, and the machine code after the call was never meant to run.

The tool is a workspace of its own, so building Fathom does not need Unicorn.
