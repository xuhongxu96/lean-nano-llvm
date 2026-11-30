import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1213: False negative due to possibly incomplete handling of `memory(argmem: ...)`

<https://github.com/AliveToolkit/alive2/issues/1213>: store observed by a call with memory(argmem: readwrite).
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

set_option maxHeartbeats 1000000 in
/-- `@tgt` does not refine `@src`, as the issue says. -/
theorem alive2_1213 :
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
" := by
  -- `%a` points into a global: `@src`'s store is defined and its call to `@f` is an event
  -- `@tgt` does not make
  llvm_disprove [ll_global_ptr% "@w = global [16 x i8] zeroinitializer" "w"]
    (module := ll_mod% "@w = global [16 x i8] zeroinitializer")

end LeanNanoLlvm.Tests.Alive2Issues
