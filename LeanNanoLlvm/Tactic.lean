import LeanNanoLlvm.Tactic.Simp
import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Tactic.PoisonElim
import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove

/-!
# Tactics

All proof and refutation tactics for LLVM IR refinement:
* `Tactic.Simp`       — `simp_llvm` / `simp_wellform` / `simp_step` and `llvm_simp` / `llvm_wf` / `llvm_step`.
* `Tactic.Symexec`    — `llvm_intro`, `llvm_symexec`, `llvm_guard`.
* `Tactic.PoisonElim` — `llvm_bv`, `llvm_poison_simp`.
* `Tactic.Refine`     — `llvm_refine`, `llvm_refine?`, `llvm_refine??`, `llvm_bool_cases`.
* `Tactic.Disprove`   — `llvm_disprove`, `llvm_disprove?`.
-/
