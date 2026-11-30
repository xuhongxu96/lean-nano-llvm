import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1213: False negative due to possibly incomplete handling of `memory(argmem: ...)`

<https://github.com/AliveToolkit/alive2/issues/1213>: store observed by a call with memory(argmem: readwrite).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- The issue's claim: `@tgt` does not refine `@src`. Not yet decided (`llvm_disprove`): external
calls with pointer arguments are not yet stepped by the refutation. -/
def alive2_1213_claim : Prop :=
  ¬ ll_refines% "declare void @f(ptr)

define void @src(ptr %a) {
entry:
  store i32 1, ptr %a, align 4
  call void @f(ptr %a) memory(argmem: readwrite) willreturn
  ret void
}
define void @tgt(ptr %a) {
entry:
  ret void
}
"

end LeanNanoLlvm.Tests.Alive2Issues
