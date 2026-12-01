import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.Disprove
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1238: Add support for allockind without allocsize

<https://github.com/AliveToolkit/alive2/issues/1238>: objectsize of an unknown allocation is -1.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- Under our semantics `@tgt` does not refine `@src` (the issue's claim, which assumes
`allockind("alloc")` makes `@myalloc` an allocator, is reversed): `allockind` has no effect here,
as in `llubi` (`difftest/BUGS.md` M7), so `@myalloc` is an external call, an event `@src` emits
and `@tgt` does not. A switch modelling `allockind` as Alive2 does (an allocation of unknown size,
no event) would make the claim hold: `llvm.objectsize`'s maximum form may then return `-1`. -/
theorem alive2_1238 :
    ¬ ll_refines% "define i64 @src() {
  %stack = call ptr @myalloc()
  %sz = call i64 @llvm.objectsize.i64.p0(ptr %stack, i1 false, i1 false, i1 false)
  ret i64 %sz
}

define i64 @tgt() {
  ret i64 -1
}

declare ptr @myalloc() allockind(\"alloc\")
declare i64 @llvm.objectsize.i64.p0(ptr, i1, i1, i1)
" := by
  llvm_disprove []

end LeanNanoLlvm.Tests.Alive2Issues
