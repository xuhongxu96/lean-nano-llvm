import LeanNanoLlvm.Refinement.Tactic
import LeanNanoLlvm.Refinement.LlText

/-!
# Alive2 issue #1372: `range` return is ignored on some library calls

<https://github.com/AliveToolkit/alive2/issues/1372>: range return excludes 0.
Our analogue was a gap in `llvm_symexec`: an external call's result (an arbitrary value of the
environment) blocked the checks of its type and return attributes.
-/

namespace LeanNanoLlvm.Tests.Alive2Issues

open LeanNanoLlvm Semantics Refinement

/-- `@tgt` refines `@src`, as the issue says. -/
theorem alive2_1372 :
    ll_refines% "declare i32 @bcmp(ptr, ptr, i64)

define i1 @src(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    %r = icmp eq i32 %c, 0
    ret i1 %r
}

define i1 @tgt(ptr %a, ptr %b, i64 %n) {
    %c = call range(i32 -2147483648, 0) i32 @bcmp(ptr %a, ptr %b, i64 %n)
    ret i1 0
}
" := by
  -- the call's result, split by its form; in range, it is negative, so not 0
  llvm_refine

end LeanNanoLlvm.Tests.Alive2Issues
