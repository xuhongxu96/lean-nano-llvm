import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Layer

Focused context-and-goal unit tests for `llvm_guard`, `llvm_intro`, `llvm_symexec`,
`llvm_simp_after_step`, `llvm_defeq_norm`, and `llvm_norm_env`.
-/

namespace LeanNanoLlvm.Tests.Tactic.Symexec

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `llvm_guard` -/

example : (1 : Nat) + 1 = 2 := by
  llvm_guard rfl

example : True := by
  fail_if_success llvm_guard (exact (rfl : (0 : Nat) = 1))
  trivial

/-! ### `llvm_intro` (residual context & goal shape) -/

/-- 0-argument definition: introduces `initMem`, `ext`, `hwfMem`, `hmono`, `hids`, `hptrw`
and leaves a `Config.IsRefinedBy` goal. -/
theorem intro_no_arguments :
    [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 0
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 0
      }
    ] := by
  llvm_intro
  have _ : MemoryState := initMem
  have _ : ExtEnv := ext
  have _ : initMem.WellFormed := hwfMem
  have _ : ext.Monotone := hmono
  exact Config.IsRefinedBy.refl _ _

/-- Multi-argument parameterized-width definition: introduces `arg0`, `arg1` with `PoisonOr` types. -/
theorem intro_two_arguments (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        %r = add i$(w) %a, %b
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %a, i$(w) %b) {
      entry:
        %r = add i$(w) %a, %b
        ret i$(w) %r
      }
    ] := by
  llvm_intro
  have _ : PoisonOr (BitVec w) := arg0
  have _ : PoisonOr (BitVec w) := arg1
  exact Config.IsRefinedBy.refl _ _

/-- Named definition constants are unfolded by `llvm_intro`. -/
private def idDef (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    ret i$(w) %x
  }
]

theorem intro_named_definition (w : Nat) : idDef w ⊒ idDef w := by
  llvm_intro
  have _ : PoisonOr (BitVec w) := arg0
  exact Config.IsRefinedBy.refl _ _

/-- `Definition.IsRefinedByWith` (`⊒[cfg]`) is unpacked by `llvm_intro`. -/
example :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒[SemanticsConfig.withUndef] [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] := by
  llvm_intro
  exact Config.IsRefinedBy.refl _ _

/-- `Definition.IsRefinedByIn` (`⊒⟨env⟩`) is unpacked by `llvm_intro`. -/
private def emptyEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[]⟩ .alive2

theorem intro_explicit_env :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] ⊒⟨emptyEnv⟩ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 %x
      }
    ] := by
  llvm_intro
  exact Config.IsRefinedBy.refl _ _

/-! ### `llvm_symexec` -/

/-- Source `unreachable` short-circuits immediately and closes the goal. -/
theorem source_unreachable (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        unreachable
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by
  llvm_intro
  llvm_symexec

/-- Source `sdiv` by 0 is immediate UB and closes the goal. -/
theorem source_sdiv_by_zero :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %r = sdiv i8 %x, 0
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 0
      }
    ] := by
  llvm_intro
  llvm_symexec

/-- Source `condBr poison` is immediate UB and closes the goal. -/
theorem source_branch_on_poison :
    [llvm-definition|
      define i8 @f() {
      entry:
        br i1 poison, label %a, label %b
      a:
        ret i8 1
      b:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] := by
  llvm_intro
  llvm_symexec

/-- Straight-line arithmetic reduces `Config.IsRefinedBy` to `RegisterValue.IsRefinedBy .id`. -/
theorem straight_line_arithmetic (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        %y = add i$(w) %x, 0
        ret i$(w) %y
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by
  llvm_intro
  llvm_symexec
  -- Residual goal is `RegisterValue.IsRefinedBy .id (.bv w _) (.bv w arg0)`.
  cases arg0 using PoisonOr.casesOn' <;> llvm_simp

/-- Symbolic `condBr` + `phi` splits on `arg0` and leaves `RegisterValue.IsRefinedBy` leaves
with `h_br` in context. -/
theorem branch_and_phi (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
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
    ] ⊒ [llvm-definition|
      define i$(w) @f(i1 %c, i$(w) %a, i$(w) %b) {
      entry:
        %r = select i1 %c, i$(w) %a, i$(w) %b
        ret i$(w) %r
      }
    ] := by
  llvm_intro
  llvm_symexec
  · -- `c = 0#1`: both sides return `%b`
    have _ : arg0 = 0#1 := h_br
    exact RegisterValue.IsRefinedBy.refl _
  · -- `c = 1#1`: both sides return `%a`
    have _ : arg0 = 1#1 := h_br
    exact RegisterValue.IsRefinedBy.refl _

/-- `llvm_symexec` stops cleanly on `alloca` without failing, leaving a `Config.IsRefinedBy` goal. -/
theorem stops_at_alloca :
    [llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32
        ret i32 0
      }
    ] ⊒ [llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32
        ret i32 0
      }
    ] := by
  llvm_intro
  llvm_symexec
  exact Config.IsRefinedBy.refl _ _

/-! ### Helper tactics: `llvm_defeq_norm`, `llvm_norm_env` -/

example (x : Nat) : ({ fst := x, snd := 0 } : Nat × Nat).fst = x := by
  llvm_defeq_norm
  rfl

example : (match (some (7 : Nat)) with | some n => n | none => 0) = 7 := by
  llvm_defeq_norm
  rfl

example : emptyEnv.cfg.extCalls = true := by
  llvm_norm_env
  rfl

example : True := by
  run_tac do
    discard <| LeanNanoLlvm.Refinement.revealConfigArg 1
    discard <| LeanNanoLlvm.Refinement.stepByExec "left"
  trivial

end LeanNanoLlvm.Tests.Tactic.Symexec
