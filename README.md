# lean-nano-llvm

A zero-dependency Lean 4 formalization of LLVM IR.

> [!WARNING]
> **Not yet human-reviewed.** The source code and documentation in this repository were largely generated with AI assistance and have **not yet been reviewed by a human**. Do not rely on them as audited specifications or proofs without independent review.

Write LLVM IR directly inside Lean, run it with a verified interpreter, and prove (or disprove) program optimizations in Lean's kernel using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Browser playground

Compare LLVM IR modules and edit Lean proofs in your browser. See the [playground setup](web/README.md).

## Examples

### 1. Prove a width-generic optimization (`llvm_refine`)

```lean
import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement
open scoped LeanNanoLlvm.AST.Syntax

theorem add_zero_generic (w : Nat) :
  [llvm-definition|
    define i$(w) @f(i$(w) %x) {
    entry:
      %r = add i$(w) %x, 0
      ret i$(w) %r
    }
  ] ⊒ [llvm-definition|
    define i$(w) @f(i$(w) %x) {
    entry:
      ret i$(w) %x
    }
  ] := by
  llvm_refine
```

Use `llvm_refine?` to print a fast `Try this:` script, or `llvm_refine??` to print the complete step-by-step proof.

### 2. Disprove an unsound optimization (`llvm_disprove`)

Adding `nsw` to `add` can turn a defined result into `poison`. `llvm_disprove` finds a counterexample and certifies the refutation in Lean's kernel:

```lean
import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

open LeanNanoLlvm LeanNanoLlvm.Refinement
open scoped LeanNanoLlvm.AST.Syntax

example : ¬ ([llvm-definition|
    define i8 @f(i8 %x, i8 %y) {
    entry:
      %r = add i8 %x, %y
      ret i8 %r
    }
  ] ⊒ [llvm-definition|
    define i8 @f(i8 %x, i8 %y) {
    entry:
      %r = add nsw i8 %x, %y
      ret i8 %r
    }
  ]) := by
  llvm_disprove
```

### 3. Module-aware refinement with external calls (`⊒⟨env⟩`)

```lean
def extVoidEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i32)]]⟩ .alive2

example : [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      %y = add i32 %x, 0
      call void @ext(i32 %y)
      ret i32 %x
    }
  ] ⊒⟨extVoidEnv⟩ [llvm-definition|
    define i32 @f(i32 %x) {
    entry:
      call void @ext(i32 %x)
      ret i32 %x
    }
  ] := by
  llvm_refine
```

### 4. Inspect or finish pure `BitVec` goals (`llvm_bv`)

When `llvm_refine` cannot close a leaf automatically, it leaves the exact `BitVec` goal `llvm_bv` produces, over `arg0`, `arg1`, ... with named poison guards:

```lean
example : [llvm-definition|
    define i8 @f(i8 noundef range(0, 10) %x) {
    entry:
      %c = icmp ult i8 %x, 10
      %r = select i1 %c, i8 %x, i8 0
      ret i8 %r
    }
  ] ⊒ [llvm-definition|
    define i8 @f(i8 noundef range(0, 10) %x) {
    entry:
      ret i8 %x
    }
  ] := by
  llvm_bv
  -- leaves pure BitVec goals over `arg0` with the range guard in context
  bv_omega
```

### 5. Run `.ll` files from the CLI

```bash
lake exe lean-nano-llvm run Tests/ll/fib.ll
lake exe lean-nano-llvm llubi --verbose < Tests/ll/fib.ll
```

`lean-nano-llvm llubi` matches upstream LLVM's [`llubi`](https://github.com/llvm/llvm-project/tree/main/llvm/tools/llubi) byte for byte, including its CLI, `--verbose` trace, diagnostics, and seeded `mt19937_64` RNG. All 246 upstream tests in `llvm/test/tools/llubi` pass unmodified under `lit` + `FileCheck`.

## Key Features

- **Zero dependencies, standard axioms only.** Pure Lean 4 (`v4.28.0`) with no Mathlib, no `sorry`, no `native_decide`, and no `partial` definitions.
- **Relational spec + sound interpreter.** `Step` models nondeterminism relationally. `execStep` / `runSteps` is a kernel-reducible interpreter proven sound against `Step`.
- **Broad LLVM IR coverage.** Bit-level memory and provenance, byte types (`bN`), `DataLayout`, IEEE-754 floats (`half` through `ppc_fp128`) with fast-math flags, control flow (`br`, `switch`, `invoke`, `phi`), attributes (`noundef`, `range`, `captures(none)`, ...), structs, fixed and scalable vectors (`<vscale x N x T>`), and intrinsics.
- **Configurable `undef`.** Defaults to `SemanticsConfig.modern` (`undef` disabled). Use `x ⊒[.withUndef] y` for legacy `undef`.

## How It Differs from Lean-MLIR and Vellvm

- **Focus on translation validation.** `lean-nano-llvm` is built to prove or disprove concrete IR rewrites (like Alive2), not to serve as a general compiler-verification framework.
- **Plain, untyped AST.** Functions are represented directly with named registers and basic blocks. We do not enforce SSA dominance or static typing in the AST, which keeps parsing and executing real `.ll` files simple.
- **No external dependencies.** Unlike Lean-MLIR (which models general MLIR dialects and uses Mathlib) or Vellvm (built in Rocq/Coq with interaction trees), `lean-nano-llvm` is a standalone Lean 4 codebase with a direct small-step relation and a matching `llubi` interpreter.

## Tactics at a Glance

| Tactic | Import | Purpose |
| --- | --- | --- |
| `llvm_refine` | `LeanNanoLlvm.Tactic.Refine` | Symbolic execution, poison elimination, and automatic closers |
| `llvm_refine?` / `llvm_refine??` | `LeanNanoLlvm.Tactic.Refine` | Print a fast `llvm_bv` script (`?`) or full step-by-step proof (`??`) |
| `llvm_bv` | `LeanNanoLlvm.Tactic.PoisonElim` | Reduce refinement to pure `BitVec` / `Bool` / `IEEEFloat` goals |
| `llvm_intro; llvm_symexec` | `LeanNanoLlvm.Tactic.Symexec` | Unpack and symbolically execute both sides |
| `llvm_disprove` / `llvm_disprove?` | `LeanNanoLlvm.Tactic.Disprove` | Find and certify a counterexample for `¬ (x ⊒ y)` |
| `llvm_simp` / `llvm_wf` / `llvm_step` | `LeanNanoLlvm.Tactic.Simp` | Layered simplifiers (`simp_llvm`, `simp_wellform`, `simp_step`) |

## Project Layout

`LeanNanoLlvm/` is split into six layers. Lower layers never import higher ones.

- **`Util/`** — small standalone libraries with no LLVM dependencies:
  - `AssocMap`, `Text`, `Hex`, `CFormat`: maps, formatting helpers, and `printf` format parsing.
  - `Poison`, `Oracle`, `Config`: `PoisonOr` values, PRNG oracle (`mt19937_64`), and `SemanticsConfig` presets (`modern`, `withUndef`, `alive2`).
  - `IEEEFloat`, `MathLib`: IEEE-754 float math (`half` through `x86_fp80` and `ppc_fp128`) and correctly rounded `libm` functions.
- **`AST/`** — LLVM IR syntax, text I/O, and Lean quotations:
  - `AST`, `DataLayout`, `VScale`, `Resolve`: core IR types, `DataLayout` queries, scalable vector instantiation, and named-type resolution.
  - `Lexer`, `Parser`, `FloatLiteral`, `Print`: `.ll` text parser (including hex, decimal, and `f0x` floats) and printer.
  - `Syntax`, `Unexpander`: `[llvm| ...]`, `[llvm-definition| ...]`, etc. with `i$(w)` antiquotations and pretty goal views.
- **`Semantics/`** — operational semantics only (no refinement or tactics):
  - `IntOps`, `FloatOps`, `Value`, `Bytes`, `FreezeUndef`, `GEP`, `Memory`, `Display`: values, scalar/vector arithmetic, bit-level memory with provenance, `bN` bytes, `freeze`/`undef`, and GEP math.
  - `Operations`, `Intrinsics/` (`Pure`, `Math`, `Constrained`, `Alloc`, `MemTransfer`, `VectorMemory`, `Libc`), `Module`, `Wellformed`: instruction evaluators, intrinsics, globals, and well-formedness checks.
  - `Machine`, `Step`, `StepLemmas`, `Behaviours`: machine state, call frames, small-step relation `Step`, and observable behaviours (`Terminates`, `AbortsAfter`, `DivergesAfter`, `Reacts`).
  - `Exec`, `Determinism`, `DeterminismInstr`: sound executable interpreter (`execStep` / `runSteps`) and determinism lemmas for choice-free steps.
- **`Refinement/`** — refinement and refutation theory (no tactic code):
  - `Memory`, `Value`, `Trace`, `Refinement`, `AttrOrder`, `Erase`: memory injections, `⊑`/`⊒` refinement, attribute ordering, and error-message erasure.
  - `Lemmas`, `ExecStep`, `FreshObject`, `LlText`: `@[simp_llvm]`/`@[simp_step]` rules, `execStep` bridges, fresh-object framing, and `ll_def%`/`ll_refines%` elaborators.
  - `Refutation/` (`Lemmas`, `Avoids`, `ExecStep`, `Reloc`, `OracleRun`): kernel-pure refutation lemmas, `Config.Avoids`, relocation certificates, and free-oracle certificates.
- **`Tactic/`** — proof automation:
  - `Simp`: `simp_llvm`, `simp_wellform`, `simp_step` and their `llvm_*` tactics.
  - `Symexec`: `llvm_intro` and `llvm_symexec` symbolic execution, plus step recording for `llvm_refine??`.
  - `PoisonElim`: `llvm_bv` reduces value refinement to pure `BitVec` / `Bool` / `IEEEFloat` goals.
  - `Refine`: `llvm_refine`, `llvm_refine?`, and `llvm_refine??` with automatic closers (`grind`, `bv_omega`, `llvm_bool_cases`).
  - `Disprove` & `Disprove/` (`Options`, `Search`, `Stepper`): `llvm_disprove` witness search and kernel-checked refutation.
- **`Run.lean` & `Llubi/`** — CLI tools:
  - `Run.lean`: `lean-nano-llvm run` executes `.ll` files with configurable semantics flags.
  - `Llubi/` (`Driver`, `AsmWriter`, `IntrinsicAttrs`): `lean-nano-llvm llubi` matches upstream `llubi`'s CLI, trace output, and intrinsic attributes.

Import only the module you need (for example `LeanNanoLlvm.Tactic.Refine` instead of the `LeanNanoLlvm` umbrella) to keep incremental builds fast. CI enforces this with `scripts/check_imports.sh`.

## Build & Tests

```bash
lake build                                                    # build library, CLI, and Tests/
bash scripts/run_ll_tests.sh                                  # standalone .ll tests
difftest/bin/langref                                          # random programs against models of LangRef
bash scripts/run_llubi_tests.sh [llvm/test/tools/llubi]       # upstream LLVM llubi suite (lit + FileCheck)
lake env lean scripts/audit_axioms.lean                       # verify standard axioms only
bash scripts/check_imports.sh                                 # verify narrow imports in Tests/
bash scripts/check_no_partial.sh                              # verify no `partial` definitions
python3 scripts/test_refine_script.py                         # verify `llvm_refine??` scripts & replay
python3 scripts/tactic_coverage.py --suite tactic --min-coverage 100  # verify 100% tactic branch coverage
```

Test suites under `Tests/`:
- [Tests/AST.lean](Tests/AST.lean) & [Tests/Unexpander/](Tests/Unexpander/) — parser, printer, and unexpander round-trips
- [Tests/Semantics/](Tests/Semantics/) — operational semantics, kernel evaluation, and `runSteps_sound`
- [Tests/Refinement/](Tests/Refinement/) — refinement, simulation, memory forwarding, and `llvm_disprove` regressions
- [Tests/Tactic/](Tests/Tactic/) — tactic unit tests (100% branch coverage across all 5 core tactic modules)
- [Tests/Rewrites/](Tests/Rewrites/), [Tests/Alive2/](Tests/Alive2/), [Tests/alive2_issues/](Tests/alive2_issues/) — optimization proofs and Alive2 regressions
- [Tests/ll/](Tests/ll/) & [Tests/llubi/](Tests/llubi/) — standalone `.ll` and upstream `llubi` suites

## Acknowledgments

This project draws inspiration from [Lean-MLIR](https://github.com/opencompl/lean-mlir) and [Vellvm](https://github.com/vellvm/vellvm), and uses upstream LLVM's [`llubi`](https://github.com/llvm/llvm-project/tree/main/llvm/tools/llubi) as a semantic reference.
