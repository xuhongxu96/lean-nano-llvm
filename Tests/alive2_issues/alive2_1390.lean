import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1390: Store through `inttoptr 0` is treated as defined when the function also has a never-executed `inttoptr` store

<https://github.com/AliveToolkit/alive2/issues/1390>: src stores to address 0: UB.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1390 :
    ll_refines% "define void @src() {
entry:
  %p = inttoptr i64 0 to ptr
  store i8 0, ptr %p, align 1
  br i1 true, label %exit, label %dead

dead:
  store i8 0, ptr inttoptr (i64 1 to ptr), align 1
  br label %exit

exit:
  ret void
}

define void @tgt() {
entry:
  store i8 0, ptr null, align 1
  ret void
}
" := by
  llvm_intro
  llvm_symexec
  -- what is left: the source at its store through `inttoptr 0`, which aborts in any
  -- well-formed memory (no object contains address 0)
  apply Config.IsRefinedBy.of_canAbort
  exact AbortsAfter.store_addr_zero (by simpa [Config.WellFormed] using hwf_exec) rfl rfl rfl rfl rfl

end LeanNanoLlvm.Tests.Alive2Issues
