import LeanNanoLlvm.Tactic.PoisonElim
import LeanNanoLlvm.AST.Syntax
import LeanNanoLlvm.Refinement.LlText

/-!
# Tactic Unit Tests: `PoisonElim` Layer (`llvm_poison_simp`, `llvm_bv`)

Focused context-and-goal unit tests verifying poison propagation, early `.poison` pruning,
unused-local skipping, and pure `BitVec` leaf extraction.
-/

namespace LeanNanoLlvm.Tests.Tactic.PoisonElim

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `llvm_poison_simp` -/

example (w : Nat) (y : PoisonOr (BitVec w)) :
    PoisonOr.IsRefinedBy PoisonOr.poison y := by
  llvm_poison_simp

example (w : Nat) (x : BitVec w) :
    PoisonOr.IsRefinedBy (PoisonOr.value x) (PoisonOr.value x) := by
  llvm_poison_simp

example (w : Nat) (x y : BitVec w) (p : Prop) [Decidable p] :
    PoisonOr.IsRefinedBy (if p then PoisonOr.poison else PoisonOr.value x) (PoisonOr.value y) ↔
      (¬ p → x = y) := by
  llvm_poison_simp

example (w : Nat) (x : BitVec w) :
    ¬ PoisonOr.IsRefinedBy (PoisonOr.value x) PoisonOr.poison := by
  llvm_poison_simp

/-! ### `llvm_bv` on direct `RegisterValue.IsRefinedBy` goals -/

/-- Reflexive `bv`, `ptr`, `void`, and `vector` goals close immediately. -/
example (w : Nat) (x : PoisonOr (BitVec w)) :
    RegisterValue.IsRefinedBy .id (.bv w x) (.bv w x) := by
  llvm_bv

example (p : PoisonOr Pointer) :
    RegisterValue.IsRefinedBy .id (.ptr 0 p) (.ptr 0 p) := by
  llvm_bv

example :
    RegisterValue.IsRefinedBy .id .void .void := by
  llvm_bv

example (a b : PoisonOr (BitVec 8)) :
    RegisterValue.IsRefinedBy .id
      (.vector (.int 8) [.bv 8 a, .bv 8 b])
      (.vector (.int 8) [.bv 8 a, .bv 8 b]) := by
  llvm_bv

/-- Pure `BitVec` identity reduced and closed by `llvm_bv`. -/
example (w : Nat) (x : PoisonOr (BitVec w)) :
    RegisterValue.IsRefinedBy .id
      (.bv w (do let a ← x; pure (a + 0#w)))
      (.bv w x) := by
  llvm_bv

/-- Multi-argument poison propagation: `unused` local is NOT split and stays `PoisonOr (BitVec w)`. -/
example (w : Nat) (x y unused : PoisonOr (BitVec w)) :
    RegisterValue.IsRefinedBy .id
      (.bv w (do let a ← x; let b ← y; pure (a + b)))
      (.bv w (do let a ← y; let b ← x; pure (a + b))) := by
  llvm_bv
  have _ : PoisonOr (BitVec w) := unused
  exact BitVec.add_comm x y

/-- `select` with symbolic condition is eliminated into pure `BitVec` leaves. -/
example (w : Nat) (c : PoisonOr (BitVec 1)) (a : PoisonOr (BitVec w)) :
    RegisterValue.IsRefinedBy .id
      (.bv w (do let c' ← c; if c' != 0#1 then a else a))
      (.bv w a) := by
  llvm_bv

/-- `llvm_bv` on a top-level definition runs `llvm_intro; llvm_symexec` and extracts the pure
`BitVec` leaf with named poison guard `h`. -/
theorem bv_on_definition (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add nsw i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = add i$(w) %y, %x
        ret i$(w) %r
      }
    ] := by
  llvm_bv
  have _ : arg0.saddOverflow arg1 = false := h
  exact BitVec.add_comm arg0 arg1

/-- `llvm_bv` leaves an unfinished `Config.IsRefinedBy` goal intact. -/
theorem bv_leaves_unfinished_goal :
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
  llvm_bv
  exact Config.IsRefinedBy.refl _ _

/-- Negative: `llvm_bv` does not close a non-trivial `BitVec` commutativity leaf on its own. -/
example : True := by
  fail_if_success
    have : ∀ x y : PoisonOr (BitVec 8),
        RegisterValue.IsRefinedBy .id
          (.bv 8 (do let a ← x; let b ← y; pure (a + b)))
          (.bv 8 (do let a ← y; let b ← x; pure (a + b))) := by
      intro x y; llvm_bv; done
  trivial

/-! ### Additional branch coverage for `PoisonElim.lean` -/

/-- `IntW` `ite` on left and right (`isRefinedBy_ite_left_intW`, `isRefinedBy_ite_right_intW`,
and `findPoisonOrLocal` on `IntW`). -/
example (w : Nat) (c : Bool) (x : IntW w) :
    RegisterValue.IsRefinedBy .id
      (.bv w (if c then x else x : IntW w))
      (.bv w (if c then x else x : IntW w)) := by
  llvm_bv

example (w : Nat) (c : Prop) [Decidable c] (x y : IntW w) :
    PoisonOr.IsRefinedBy (α := BitVec w)
      (if c then x else .poison : IntW w)
      (if c then x else y : IntW w) := by
  llvm_poison_simp
  refine ⟨fun _ => ?_, fun hnc hc => absurd hc hnc⟩
  cases x using PoisonOr.casesOn' <;> llvm_simp

/-- `FloatW` refinement (`RegisterValue.isRefinedBy_float_iff_poisonOr` + `findPoisonOrLocal`). -/
example (x : FloatW .float) :
    RegisterValue.IsRefinedBy .id
      (.float .float (do let a ← x; pure a))
      (.float .float x) := by
  llvm_bv

/-- `findPoisonOrLocal` picks up a `PoisonOr` local that occurs in a `Prop` hypothesis. -/
example (x : PoisonOr (BitVec 8)) (y : BitVec 8)
    (hx : x = .value y) :
    PoisonOr.IsRefinedBy (PoisonOr.value y) (PoisonOr.value y) := by
  llvm_bv

/-- `splitPoisonLocals` keeps a `.poison` branch when it does NOT close by poison propagation. -/
example (x : PoisonOr (BitVec 8)) (hx : x = .value 0#8) :
    RegisterValue.IsRefinedBy .id (.bv 8 (.value 0#8)) (.bv 8 x) := by
  llvm_bv
  cases hx
  rfl

/-- `reduceGoal`: `And.intro` (conjunction) and `byCases` on an `if` inside `PoisonOr.IsRefinedBy`. -/
example (c : Bool) (x : BitVec 8) :
    PoisonOr.IsRefinedBy (PoisonOr.value (if c then x else x)) (PoisonOr.value x) := by
  llvm_bv

/-- `reduceGoal`: `split` fallback on a `match` inside `PoisonOr.IsRefinedBy`. -/
example (o : Option (BitVec 8)) (x : BitVec 8) :
    PoisonOr.IsRefinedBy
      (match o with | some v => .value v | none => .poison)
      (match o with | some v => .value v | none => .value x) := by
  llvm_bv

/-- `reduceGoal`: pure `BitVec` leaf with an `if` (`!hasPoisonStructure`) is left untouched. -/
example (c : Bool) (x y : BitVec 8) :
    (if c then x + y else y + x) = y + x := by
  llvm_bv
  exact BitVec.add_comm x y

/-- `llvm_bv` directly on a `Config.IsRefinedBy` goal runs `llvm_symexec` first. -/
theorem bv_on_config_goal (w : Nat) :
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
  llvm_bv

/-- `reduceGoal`: `And.intro` (conjunction split). -/
example (a b : BitVec 8) :
    (a + b = b + a) ∧ (a ^^^ b = b ^^^ a) := by
  llvm_bv
  · exact BitVec.add_comm a b
  · exact BitVec.xor_comm a b

/-- `reduceGoal`: `findClosedIteCond` + `byCases` on an `if` inside an unreduced
`PoisonOr.IsRefinedBy` goal. -/
example (c : Bool) (f : BitVec 8 → PoisonOr (BitVec 8)) :
    PoisonOr.IsRefinedBy
      (f (if c then 1#8 else 2#8))
      (f (if c then 1#8 else 2#8)) := by
  llvm_bv
  · cases f 1#8 using PoisonOr.casesOn' <;> llvm_simp
  · cases f 2#8 using PoisonOr.casesOn' <;> llvm_simp

/-- `reduceValueGoal`: goal with `< 3` app args (`True`, L281), non-scalar `simp_llvm; refl`
(L287), and scalar `simp_llvm; with_reducible refl` (L289). -/
example : True := by
  llvm_bv

example (p : PoisonOr Pointer) :
    RegisterValue.IsRefinedBy .id
      (.ptr 0 (if true then p else .poison))
      (.ptr 0 p) := by
  llvm_bv

example (x y : PoisonOr (BitVec 8)) :
    RegisterValue.IsRefinedBy .id
      (.bv 8 (Semantics.and x y))
      (.bv 8 (do let a ← x; let b ← y; .value (a &&& b))) := by
  llvm_bv

/-! ### Direct internal helper tests for 100% branch coverage of `PoisonElim.lean` -/

open Lean Elab Tactic in
/-- Fuel=0 base cases for `splitPoisonLocals` (L148) and `reduceGoal` (L219), plus shared-mvar
`g'.isAssigned` skip (L319). -/
example : True := by
  run_tac do
    splitPoisonLocals 0
    discard (reduceGoal 0)
    let g ← getMainGoal
    setGoals [g, g]
    evalTactic (← `(tactic| llvm_bv))

open Lean Elab Tactic in
/-- Direct `reduceGoal` calls hitting L248 (`simp only [h, ↓reduceIte]` closes branch) and L250
(`poisonSimp` closes branch). -/
example (c : Bool) (f : BitVec 8 → PoisonOr (BitVec 8)) :
    if c then True else PoisonOr.IsRefinedBy (f 1#8) (f 1#8) := by
  run_tac do
    let gs ← reduceGoal 10
    setGoals gs
  cases f 1#8 using PoisonOr.casesOn' <;> llvm_simp

open Lean Elab Tactic in
example (c : Bool) (f : BitVec 8 → PoisonOr (BitVec 8)) :
    if c then PoisonOr.IsRefinedBy .poison (f 1#8) else PoisonOr.IsRefinedBy (f 2#8) (f 2#8) := by
  run_tac do
    let gs ← reduceGoal 10
    setGoals gs
  cases f 2#8 using PoisonOr.casesOn' <;> llvm_simp

/-! ### Returned pointers (`llvm_ptr_widths`, `llvm_ptr_simp`, `match` discriminant splits) -/

/-- With `inbounds` on the source only, `llvm_bv` splits whether the base resolves to an object
and the base's provenance, and leaves the wildcard pointer the source narrows (not a refinement,
see `Tests/Rewrites/Gep.lean`). -/
example : True := by
  fail_if_success
    have : ll_refines% "define ptr @src(ptr %p) {
  %a = getelementptr inbounds i8, ptr %p, i64 8
  %b = getelementptr i8, ptr %a, i64 4
  ret ptr %b
}" "@src" against "define ptr @tgt(ptr %p) {
  %b = getelementptr i8, ptr %p, i64 12
  ret ptr %b
}" "@tgt" := by
      llvm_bv
      done
  trivial

/-- `llvm_ptr_widths` fails without a pointer width hypothesis. -/
example : True := by
  fail_if_success llvm_ptr_widths
  trivial

/-- `llvm_ptr_widths` fails when no pointer argument has a known width. -/
example (_h : RegisterValue.ptrWidthsOkListB AST.DataLayout.default64LE [.bv 8 .poison] = true) :
    True := by
  fail_if_success llvm_ptr_widths
  trivial

open Lean Elab Tactic in
/-- For a pointer, `reduceGoalWith` does not split an `if` whose condition is already a
hypothesis: `simp only [h]` with `h : 64 = w` leaves `if 64 = w` in place, and splitting it again
would not end. -/
example (w : Nat) (h : 64 = w) (x y : PoisonOr (BitVec 8)) :
    PoisonOr.IsRefinedBy (if 64 = w then x else y) x := by
  run_tac do
    let gs ← reduceGoalWith true 5
    setGoals gs
  rw [if_pos h]
  cases x using PoisonOr.casesOn' <;> llvm_simp

open Lean Elab Tactic Meta in
/-- `findMatchDiscr` skips a discriminant under a binder (`m`), one of a type that is not an
inductive type (`a : α`, `v : IntW 8`, a `def`), and picks `n`. -/
example (α : Type) (a : α) (v : IntW 8) (n : Nat) :
    (match a, v, n with | _, _, 0 => True | _, _, _ => True) ∧
      ∀ m : Nat, (match m with | 0 => True | _ => True) := by
  run_tac withMainContext do
    let some d ← findMatchDiscr (← instantiateMVars (← getMainTarget)) | throwError "no discriminant"
    unless d.isFVar && (← d.fvarId!.getUserName) == `n do throwError "picked {d}"
  constructor
  · split <;> trivial
  · intro m; split <;> trivial

end LeanNanoLlvm.Tests.Tactic.PoisonElim
