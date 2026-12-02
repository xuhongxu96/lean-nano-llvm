import LeanNanoLlvm.Tactic.Symexec.Core
import LeanNanoLlvm.Tactic.Symexec.Step
import LeanNanoLlvm.Tactic.Symexec.Exec
import LeanNanoLlvm.Tactic.Symexec.Loop

/-!
# Symbolic Execution (`llvm_intro`, `llvm_symexec`, `llvm_guard`)

The first two layers of the refinement pipeline (see `LeanNanoLlvm.Tactic.Refine` for the
whole pipeline and when to use each layer):

1. `llvm_intro`   — Unpacks `Definition.IsRefinedBy*`, checks signature compatibility, introduces
                    `initMem` and `args`, destructures `args` into `arg0`, `arg1`, ... for any
                    arity, and reduces `initCallConfig` on both sides to `.running` states.
2. `llvm_symexec` — Dispatches on the head AST constructor of the current instruction/terminator
                    to symbolically execute source and target, short-circuiting on source `.ub` /
                    `CanAbort` and reducing `.halted` vs `.halted` to
                    `RegisterValue.IsRefinedBy .id retX retY`.

Submodules:
- `Symexec.Core`: `llvm_guard`, script recording, `llvm_intro`, `NextAction`/`inspectConfig`, and
  post-step simplification (`llvm_simp_after_step`, `llvm_defeq_norm`, `llvm_norm_nocapture`).
- `Symexec.Step`: source/target step dispatch, `tryFinishHalted`, poison/branch/switch splitting.
- `Symexec.Exec`: interpreter fallback (`llvm_exec_step`), `trySplitIte`, `llvm_reveal_config`.
- `Symexec.Loop`: `stepAvoids`, `llvm_split_ext_result`, `llvm_norm_env`, and `llvm_symexec`.

All tactics produce standard kernel proof terms using only `{propext, Classical.choice,
Quot.sound}` (no `bv_decide`, `native_decide`, or `Lean.ofReduceBool`).
-/
