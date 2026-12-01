import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1360: missed alarm bug

<https://github.com/AliveToolkit/alive2/issues/1360>: frozen value passed to a call and returned.
Our analogue was a gap in `llvm_disprove`: a source with a value choice (here `freeze`) was
refuted only against a target without events.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1360 :
    ¬ ll_refines% "declare void @g(i32)

define i32 @src() {
  %x = freeze i32 poison
  call void @g(i32 %x)
  ret i32 %x
}

define i32 @tgt() {
  call void @g(i32 0)
  ret i32 1
}
" := by
  -- for every value `%x` may take: `g(x)` meets the target's `g(0)` only if `x = 0`,
  -- and then `@src` returns 0, not 1
  llvm_disprove []

end LeanNanoLlvm.Tests.Alive2Issues
