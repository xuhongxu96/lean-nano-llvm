# lean-nano-llvm

A zero-dependency Lean 4 formalization of LLVM IR.

Write LLVM IR directly inside Lean, run it with a verified interpreter, and prove (or disprove) program optimizations in Lean's kernel using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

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

`lean-nano-llvm llubi` reproduces LLVM `llubi`'s CLI, `--verbose` trace, diagnostics, and seeded `mt19937_64` RNG byte for byte. All 246 upstream tests in `llvm/test/tools/llubi` pass unmodified under `lit` + `FileCheck`.

## Key Features

- **Zero dependencies, standard axioms only.**
  Pure Lean 4 (`v4.28.0`), no Mathlib, no `sorry`, no `native_decide`, and no `partial` definitions.
- **Relational specification + proven-sound interpreter.**
  `Step` (`Semantics/Step.lean`) models nondeterminism relationally; `execStep` / `runSteps` (`Semantics/Exec.lean`) is kernel-reducible and proven sound against `Step`.
- **Full LLVM IR semantics.**
  Bit-level memory & provenance, byte types (`bN`), `DataLayout`, IEEE-754 floats (`half` through `ppc_fp128`) with fast-math flags, control flow (`br`, `switch`, `invoke`, `phi`), value attributes (`noundef`, `range`, `captures(none)`, ...), structs, fixed & scalable vectors (`<vscale x N x T>`), and intrinsics.
- **Configurable `undef`.**
  Defaults to `SemanticsConfig.modern` (`undefMode := .disabled`). Opt into legacy `undef` with `x ⊒[.withUndef] y`.

## Tactics at a Glance

| Tactic | Import | Purpose |
| --- | --- | --- |
| `llvm_refine` | `LeanNanoLlvm.Tactic.Refine` | Symbolic execution + poison elimination + automatic closers |
| `llvm_refine?` / `llvm_refine??` | `LeanNanoLlvm.Tactic.Refine` | Emit a fast `llvm_bv` script (`?`) or full expanded proof (`??`) |
| `llvm_bv` | `LeanNanoLlvm.Tactic.PoisonElim` | Reduce refinement to pure `BitVec`/`Bool`/`IEEEFloat` goals |
| `llvm_intro; llvm_symexec` | `LeanNanoLlvm.Tactic.Symexec` | Unpack and symbolically execute both sides |
| `llvm_disprove` / `llvm_disprove?` | `LeanNanoLlvm.Tactic.Disprove` | Find and certify a counterexample for `¬ (x ⊒ y)` |
| `llvm_simp` / `llvm_wf` / `llvm_step` | `LeanNanoLlvm.Tactic.Simp` | Layered simplifiers (`simp_llvm`, `simp_wellform`, `simp_step`) |

## Project Layout

`LeanNanoLlvm/` is organized into clean, non-overlapping layers:

- **`Util/`** — generic building blocks (`AssocMap`, `Poison`, `Oracle`, `IEEEFloat`, `MathLib`, `CFormat`, `Hex`, `Text`, `Config`).
- **`AST/`** — IR syntax (`AST`, `DataLayout`, `VScale`, `Resolve`), text I/O (`Lexer`, `Parser`, `Print`, `FloatLiteral`), and quasiquotations (`Syntax`, `Unexpander`).
- **`Semantics/`** — pure operational semantics (no refinement definitions): `IntOps`, `FloatOps`, `Memory`, `Value`, `Display`, `Bytes`, `FreezeUndef`, `GEP`, `Operations`, `Intrinsics/`, `Machine`, `Step`, `StepLemmas`, `Exec`, `Behaviours`, `Determinism`, `DeterminismInstr`, `Module`, `Wellformed`.
- **`Refinement/`** — pure refinement and refutation theory (no tactic elaborators): `Memory`, `Value`, `Trace`, `Refinement`, `AttrOrder`, `Lemmas`, `ExecStep`, `FreshObject`, `LlText`, `Refutation/` (`Lemmas`, `Avoids`, `Reloc`, `OracleRun`).
- **`Tactic/`** — all tactics: `Simp`, `Symexec`, `PoisonElim`, `Refine`, `Disprove` + `Disprove/` (`Options`, `Search`, `Stepper`).
- **`Run.lean` & `Llubi/`** — CLI frontends (`lean-nano-llvm run` and `lean-nano-llvm llubi`).

To keep incremental builds fast, import the specific module you need (e.g. `LeanNanoLlvm.Tactic.Refine` or `LeanNanoLlvm.Tactic.Disprove`) rather than the `LeanNanoLlvm`, `LeanNanoLlvm.Refinement`, or `LeanNanoLlvm.Tactic` umbrellas (`scripts/check_imports.sh` enforces this in CI).

## Build & Tests

```bash
lake build                                                    # build library, CLI, and Tests/
bash scripts/run_ll_tests.sh                                  # standalone .ll tests
bash scripts/run_llubi_tests.sh [llvm/test/tools/llubi]       # upstream LLVM llubi suite (lit + FileCheck)
lake env lean scripts/audit_axioms.lean                       # verify standard axioms only
bash scripts/check_imports.sh                                 # verify narrow imports in Tests/
bash scripts/check_no_partial.sh                              # verify no `partial` definitions
python3 scripts/test_refine_script.py                         # verify `llvm_refine??` scripts & replay
```

Test suites under `Tests/`:
- [Tests/AST.lean](Tests/AST.lean) & [Tests/Unexpander/](Tests/Unexpander/) — parser, printer, and unexpander round-trips
- [Tests/Semantics/](Tests/Semantics/) — operational semantics and `runSteps_sound`
- [Tests/Refinement/](Tests/Refinement/) — refinement, simulation, memory forwarding, and disproofs
- [Tests/Rewrites/](Tests/Rewrites/), [Tests/Alive2/](Tests/Alive2/), [Tests/alive2_issues/](Tests/alive2_issues/) — optimization proofs and Alive2 regressions
- [Tests/ll/](Tests/ll/) & [Tests/llubi/](Tests/llubi/) — standalone `.ll` and upstream `llubi` suites

## Acknowledgments

This project adapts ideas and code from [Lean-MLIR](https://github.com/opencompl/lean-mlir), uses upstream LLVM's `llubi` (`llvm/tools/llubi`) as a semantic reference, and builds on prior LLVM formalizations such as [Vellvm](https://github.com/vellvm/vellvm).
