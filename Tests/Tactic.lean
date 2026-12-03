import Tests.Tactic.Simp
import Tests.Tactic.Symexec
import Tests.Tactic.SymexecExtra
import Tests.Tactic.SymexecExt
import Tests.Tactic.SymexecCoverage
import Tests.Tactic.SymexecEdge
import Tests.Tactic.SymexecInternals
import Tests.Tactic.SymexecDispatch
import Tests.Tactic.PoisonElim
import Tests.Tactic.Refine
import Tests.Tactic.Disprove
import Tests.Tactic.DisproveSearch
import Tests.Tactic.DisproveReloc
import Tests.Tactic.DisproveStepper

/-!
# Tactic Unit Tests

One module per tactic layer under `Tests/Tactic/`, mirroring `LeanNanoLlvm/Tactic/`:

* `Tests.Tactic.Simp`       — `llvm_simp`, `llvm_wf`, `llvm_step`.
* `Tests.Tactic.Symexec`    — `llvm_guard`, `llvm_intro`, `llvm_symexec`, `llvm_defeq_norm`, `llvm_norm_env`.
* `Tests.Tactic.PoisonElim` — `llvm_poison_simp`, `llvm_bv`.
* `Tests.Tactic.Refine`     — `llvm_bool_cases`, `llvm_refine`, `llvm_refine?`.
* `Tests.Tactic.Disprove`   — `llvm_disprove`, witness options, `llvm_disprove?`.
-/
