import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Target-Side Splits, Fallbacks, and Helper Edge Cases

Dedicated fast module covering target-only `condBr`/`switch`/`freeze`/`ptrtoint` splits,
`stepSourceAction`/`stepTargetAction` catch fallbacks (`fneg nsz`, `undef`), repeated `udiv`
(`trySplitIte` reuse), pointer-returning external calls (`splitExtResultCase`),
`trySubstClosedEqs`, `tryFinishHalted` general fallback, `llvm_simp_after_step`, and
`llvm_defeq_norm` edge cases.
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecCoverage

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### Target-only splits (`symexecLoop` L1934, L1936, L1938, L1940 & `switchValue?` target) -/

/-- Target-only `condBr`: source is straight-line `select`, target branches on `noundef %c`. -/
theorem target_only_branch (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 noundef %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 noundef %c, i$(w) %a, i$(w) %b) {
      entry:
        br i1 %c, label %t, label %f
      t:
        br label %merge
      f:
        br label %merge
      merge:
        %r = phi i$(w) [%a, %t], [%b, %f]
        ret i$(w) %r
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-- Target-only `switch`: source returns constant 10, target switches on `noundef %x`. -/
theorem target_only_switch :
    [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        ret i8 10
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 noundef %x) {
      entry:
        switch i8 %x, label %d [i8 0, label %z]
      z:
        ret i8 10
      d:
        ret i8 10
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-- Target-only `freeze`: source returns `%x`, target freezes `%x`. -/
theorem target_only_freeze :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = freeze i8 %x
        ret i8 %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  · llvm_simp
  · exact RegisterValue.IsRefinedBy.refl _

/-- Target-only `ptrtoint` exercises `stepByExec "right"` (`stepLastResort` L1835). -/
theorem target_only_ptrtoint :
    [llvm-definition|
      define i64 @f(ptr %p) {
      entry:
        ret i64 0
      }
    ] ⊒ [llvm-definition|
      define i64 @f(ptr %p) {
      entry:
        %x = ptrtoint ptr %p to i64
        ret i64 0
      }
    ] := by
  llvm_intro
  llvm_symexec
  · exact RegisterValue.IsRefinedBy.refl _
  · exact RegisterValue.IsRefinedBy.refl _

/-! ### Fast-path catch fallbacks & `trySplitIte` reuse -/

/-- `fneg nsz` fails `evalFloatUnaryExec_fneg_no_nsz` on both source & target, hitting catch
branches and falling back to `stepByExec`. -/
theorem fneg_nsz_falls_back :
    [llvm-definition|
      define float @f() {
      entry:
        %y = fneg nsz float 1.0
        ret float %y
      }
    ] ⊒ [llvm-definition|
      define float @f() {
      entry:
        %y = fneg nsz float 1.0
        ret float %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `extractvalue` is outside the O(1) fast-path dispatch, exercising `else return false` on both
sides and falling back to `stepByExec "left"` and `"right"`. -/
theorem extractvalue_falls_back :
    [llvm-definition|
      define i8 @f() {
      entry:
        %y = extractvalue {i8, i8} {i8 1, i8 2}, 0
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %y = extractvalue {i8, i8} {i8 1, i8 2}, 0
        ret i8 %y
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- Repeated `udiv` with the same symbolic divisor exercises `trySplitIte` reuse of `h_ite_sym`. -/
theorem repeated_udiv_same_divisor :
    [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %a = udiv i8 %x, %y
        %b = udiv i8 %a, %y
        ret i8 %b
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x, i8 %y) {
      entry:
        %a = udiv i8 %x, %y
        %b = udiv i8 %a, %y
        ret i8 %b
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals exact RegisterValue.IsRefinedBy.refl _

/-- Pointer-returning external call exercises `splitExtResultCase` non-`bv` / `nullOf` branch. -/
theorem call_returning_pointer :
    [llvm-definition|
      define i1 @f() {
      entry:
        %p = call ptr @ext_p()
        %c = icmp eq ptr %p, null
        ret i1 %c
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare ptr @ext_p()]]⟩ .alive2⟩
    [llvm-definition|
      define i1 @f() {
      entry:
        %p = call ptr @ext_p()
        %c = icmp eq ptr %p, null
        ret i1 %c
      }
    ] := by
  llvm_intro
  llvm_symexec
  all_goals first | exact RegisterValue.IsRefinedBy.refl _ | exact Config.IsRefinedBy.refl _ _

/-! ### Direct helper tactic edge cases -/

/-- `llvm_simp_after_step` closing a goal directly (`| none => replaceMainGoal []`). -/
example : (1 : Nat) = 1 := by
  llvm_simp_after_step

/-- `llvm_defeq_norm` with loose bvars (L402), applied projection (L404), and symbolic `match` (L432). -/
example (o : Option Nat) :
    (fun x : Nat => ({ fst := x, snd := 0 } : Nat × Nat).fst) 5 = 5 ∧
    (match o with | some n => n | none => 0) = (match o with | some n => n | none => 0) := by
  llvm_defeq_norm
  exact ⟨rfl, rfl⟩

end LeanNanoLlvm.Tests.Tactic.SymexecCoverage
