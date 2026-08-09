# L₃ — An Optimizing Compiler and Runtime for a Functional Language

A complete implementation of **L₃** (*Lisp-Like Language*), a small functional language in the Scheme family: a multi-pass optimizing compiler written in **Scala 3**, plus **two independent virtual machines** — one in **C**, one in **Rust** — each with its own garbage collector.

Source programs are compiled through a continuation-passing-style (CPS) intermediate representation, optimized, closure-converted, register-allocated, and emitted as bytecode for a custom virtual machine.

Built for *Advanced Compiler Construction* (CS-420) at EPFL.

---

## Compilation pipeline

```
 L₃ source (.l3 / .l3m)
        │
        ├─ parser + name analyzer            resolve identifiers, expand modules
        │
        ├─ CL3ToCPSTranslator                AST → high-level CPS
        ├─ HighCPSOptimizer                  shrinking + inlining (high level)
        │
        ├─ CPSValueRepresenter               tagged value representation
        │                                    + flat closure conversion
        ├─ CPSHoister                        lift all functions to top level
        ├─ FlatCPSOptimizer                  shrinking + inlining (flat level)
        │
        ├─ CPSConstantNamer                  name large constants
        ├─ CPSRegisterAllocator              assign virtual names to registers
        ├─ CPSToASMTranslator                CPS → assembly
        ├─ ASMLabelResolver                  labels → offsets
        └─ ASMFileWriter                     emit .l3a bytecode
                 │
                 ▼
         Virtual machine (C or Rust)
         bytecode interpreter + mark-and-sweep GC
```

Each stage has a matching interpreter (`CL3Interpreter`, `HighCPSInterpreter`, `LowCPSInterpreter`, `FlatCPSInterpreter`, `ASMInterpreter`) so any intermediate representation can be executed directly, which makes it possible to bisect a miscompilation to the exact pass that introduced it.

---

## What the compiler does

### CPS translation

The AST is translated into continuation-passing style using three mutually recursive translation contexts: `nonTail`, `tail`, and `cond`.

The `cond` context implements the *optimized* translation of conditionals — boolean tests that feed directly into an `if` compile straight to control flow instead of materializing a boolean value and testing it afterwards. It special-cases the shapes produced by `and`, `or`, `not`, and conditionals with literal branches, eliminating a substantial amount of redundant branching before any optimization pass runs.

### Value representation

All L₃ values are lowered to a uniform 32-bit tagged word encoding, so the runtime can distinguish integers, characters, booleans, unit, and heap pointers from a single machine word without a separate type field. Every L₃ primitive is rewritten into the corresponding sequence of untagged shifts, masks and arithmetic operations, with the encodings chosen so that common operations (addition, comparison, block access) lower to as few instructions as possible.

### Closure conversion

Functions become **flat closures**: a heap block whose first slot holds the code pointer and whose remaining slots hold the values of the function's free variables. Free variables are computed by a dedicated analysis over the CPS tree.

Mutually recursive function groups are handled with a two-phase scheme — *allocate every closure block first, then fill them all in* — so that closures in the same group can capture one another without a cyclic-initialization problem.

### CPS optimizer

The optimizer runs at two points in the pipeline (before and after value representation) and combines two engines, iterated to a fixpoint and driven by a **census** that tracks how often every name is used and applied.

**Shrinking optimizations** — always reduce program size, so they can be applied greedily:

| Optimization | Description |
|---|---|
| Dead-code elimination | Drop pure bindings whose result is never used |
| Constant folding | Evaluate primitives with literal arguments at compile time |
| Neutral / absorbing elements | `x + 0 → x`, `x * 0 → 0`, `x / 1 → x`, … |
| Same-argument reduction | `x - x → 0`, `x / x → 1`, `x & x → x`, … |
| Common-subexpression elimination | Reuse an already-computed identical pure primitive |
| `if` folding | Resolve tests with constant or identical operands into a direct jump |
| Shrinking inlining | Inline functions and continuations applied exactly once |

**General inlining** — size-bounded inlining of small functions and continuations, with a growth factor that caps total program growth. Tree copying is hygienic: every inlined body is rebuilt with fresh names and substitutions applied over both the value and the continuation environment.

The optimizer is instrumented with a statistics pass that counts emitted nodes and primitives, so the effect of each optimization on real programs can be measured rather than assumed.

---

## What the virtual machines do

Two fully independent implementations of the same bytecode machine, in **C** (`vm/c`) and **Rust** (`vm/rust`): instruction decoding, register-windowed call frames, `call`/`ret`, arithmetic and comparison, heap block allocation and access, and character I/O.

### Garbage collection

Both VMs implement a **mark-and-sweep** collector over a segregated-free-list heap:

- **Non-recursive marking.** An explicit, growable mark stack replaces recursive traversal, so deeply nested or long chained object graphs cannot overflow the host stack.
- **Bitmap of valid block starts.** A bit per heap word records where real blocks begin, so an arbitrary word can be checked for being a genuine heap pointer before it is followed — necessary because tagged scalars and pointers share the same machine word.
- **Segregated free lists.** Free blocks are bucketed by size; allocation tries an exact-fit bucket first, then falls back to a first-fit scan across larger buckets, splitting the chosen block and returning the remainder to the appropriate list.
- **Coalescing sweep.** The sweep phase rebuilds the free lists from scratch and merges adjacent free blocks, keeping fragmentation from compounding across collection cycles.

---

## Repository layout

| Directory | Contents |
|---|---|
| [`compiler/`](compiler/) | The L₃ compiler (Scala 3, sbt) |
| [`vm/c/`](vm/c/) | The C virtual machine |
| [`vm/rust/`](vm/rust/) | The Rust virtual machine |
| [`vm/test/`](vm/test/) | VM test suite (shelltestrunner) |
| [`library/`](library/) | The L₃ standard library |
| [`examples/`](examples/) | Example programs and benchmarks |
| [`tests/`](tests/) | Compiler test programs |

---

## Building and running

### Compiler

From the `compiler` directory, using sbt:

```shell
$ sbt
> run ../examples/unimaze.l3m
```

For faster repeated runs, package a launcher script once:

```shell
> stage
$ ../compiler/target/universal/stage/bin/l3c unimaze.l3m
```

Either way the compiler produces an `out.l3a` bytecode file.

### C virtual machine

```shell
$ cd vm/c
$ make vm
$ ./bin/vm ../../compiler/out.l3a
```

The `-m` option sets the total memory size (code and heap) in bytes.

### Rust virtual machine

```shell
$ cd vm/rust
$ cargo build --release
$ ./target/release/l3vm ../../compiler/out.l3a
```

---

## Testing

The compiler test suite runs from sbt:

```shell
> test
```

It covers every language construct and primitive, plus hand-written edge cases for higher-order functions, mutual recursion, zero-argument functions, and tests used as first-class values ([`tests/`](tests/)).

The VM suite uses [shelltestrunner](https://github.com/simonmichael/shelltestrunner) and runs the same programs against either VM:

```shell
$ cd vm/test
$ shelltest -D VM=../c/bin/vm .              # C VM
$ shelltest -D VM=../rust/target/release/l3vm .   # Rust VM
```

Both the compiler and the collectors are validated end to end against the benchmark programs in [`examples/`](examples/) — n-queens, Sudoku, maze generation and solving, arbitrary-precision arithmetic, and Conway's Game of Life — which are allocation-heavy enough to exercise repeated garbage collection cycles.
