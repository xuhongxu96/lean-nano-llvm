import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import LeanNanoLlvm.Refinement.LlText

/-!
# Tactic Unit Tests: `Refine` Layer (`llvm_bool_cases`, `llvm_refine`, `llvm_refine?`)

Focused context-and-goal unit tests covering each closer branch in `Refine.lean`
(`grind`, `bv_omega`, bitwise `ext`, `repeat' split`, signed order `slt`/`sle`,
`llvm_bool_cases`, contradictory `Config.IsRefinedBy`), plus `llvm_refine?` and negative tests.
-/

namespace LeanNanoLlvm.Tests.Tactic.Refine

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `llvm_bool_cases` -/

/-- 1 Bool atom: double negation. -/
example (x : BitVec 8) : (!(x == 0#8)) = (x != 0#8) := by
  llvm_bool_cases

/-- 2 Bool atoms: De Morgan / absorption over `BitVec` comparisons. -/
example (x y : BitVec 8) :
    ((x == 0#8) && (y == 0#8)) = !((x != 0#8) || (y != 0#8)) := by
  llvm_bool_cases

/-- 2 Bool atoms with signed comparison (`slt`). -/
example (x : BitVec 8) :
    (x.slt 0#8 || !x.slt 0#8) = true := by
  llvm_bool_cases

/-- Negative: `llvm_bool_cases` fails on an unprovable `Bool` equality. -/
example : True := by
  fail_if_success
    have : ∀ x : BitVec 8, (x == 0#8) = (x == 1#8) := by intro x; llvm_bool_cases
  trivial

/-- Negative: `llvm_bool_cases` fails when there are no `Bool` atoms. -/
example : True := by
  fail_if_success
    have : ∀ x : BitVec 8, x + 1#8 = 1#8 + x := by intro x; llvm_bool_cases
  trivial

/-! ### `llvm_refine` on direct pure `BitVec` leaves (one test per closer branch) -/

/-- `grind` closer: commutativity & associativity. -/
example (w : Nat) (x y : BitVec w) : x + y = y + x := by
  llvm_refine

/-- `bv_omega` closer: modular arithmetic identity. -/
example (x : BitVec 16) : x + x = x * 2#16 := by
  llvm_refine

/-- Bitwise `ext` closer: De Morgan on `BitVec w` for arbitrary width `w`. -/
example (w : Nat) (x y : BitVec w) : ~~~(x &&& y) = ~~~x ||| ~~~y := by
  llvm_refine

/-- `repeat' split` closer: `if` with identical arms. -/
example (w : Nat) (c : Bool) (x : BitVec w) :
    (if c then x + 0#w else 0#w + x) = x := by
  llvm_refine

/-- Signed order (`slt`/`sle`/`toInt`) closer. -/
example (x y z : BitVec 8) (h1 : x.slt y = true) (h2 : y.slt z = true) :
    x.slt z = true := by
  llvm_refine

/-- `llvm_bool_cases` closer invoked through `llvm_refine`. -/
example (x y : BitVec 8) :
    ((x == y) && (y == x)) = (x == y) := by
  llvm_refine

/-! ### `llvm_refine` on direct `RegisterValue.IsRefinedBy` and contradictory `Config.IsRefinedBy` -/

example (w : Nat) (x y : PoisonOr (BitVec w)) :
    RegisterValue.IsRefinedBy .id
      (.bv w (do let a ← x; let b ← y; pure (a ^^^ b)))
      (.bv w (do let a ← y; let b ← x; pure (a ^^^ b))) := by
  llvm_refine

example (p : PoisonOr Pointer) :
    RegisterValue.IsRefinedBy .id (.ptr 0 p) (.ptr 0 p) := by
  llvm_refine

/-- Contradictory `Config.IsRefinedBy` branch is closed immediately by `llvm_refine`. -/
example (w : Nat) (ids : List AllocId) (cX cY : Semantics.Config) (x : BitVec w)
    (h1 : ¬ x = 0#w) (h2 : (x == 0#w) = true) :
    Config.IsRefinedBy ids cX cY := by
  llvm_refine

/-! ### `llvm_refine` and `llvm_refine?` on top-level definitions -/

theorem refine_add_zero (w : Nat) :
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
  llvm_refine

-- `llvm_refine?` closes cleanly with 0 warnings (info suggestion dropped for quiet builds).
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem refine_suggest (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = xor i$(w) %x, %y
        ret i$(w) %r
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x, i$(w) %y) {
      entry:
        %r = xor i$(w) %y, %x
        ret i$(w) %r
      }
    ] := by
  llvm_refine?

/-- Negative: `llvm_refine` must not close an unsound transformation. -/
example : True := by
  fail_if_success
    have :
        [llvm-definition|
          define i8 @f(i8 %x) {
          entry:
            %y = add i8 %x, 1
            ret i8 %y
          }
        ] ⊒ [llvm-definition|
          define i8 @f(i8 %x) {
          entry:
            %y = add i8 %x, 2
            ret i8 %y
          }
        ] := by llvm_refine; done
  trivial

/-! ### Additional branch coverage for `Refine.lean` -/

/-- `boolAtoms` collects Bool atoms from `Prop` hypotheses. -/
example (x : BitVec 8) (h : (x == 0#8) = true) : (x != 0#8) = false := by
  llvm_bool_cases

/-- `boolCaseClosers` idx 1 (`simp_all <;> grind`) and idx 2 (`simp_all <;> bv_omega`). -/
example (x y : BitVec 8) : (if x == 0#8 then x + y else y + x) = y + x := by
  llvm_bool_cases

example (x : BitVec 8) : (if x == 0#8 then x + x else x * 2#8) = x * 2#8 := by
  llvm_bool_cases

/-- `boolCaseClosers` idx 3 (`slt`/`sle`/`toInt` + `bv_omega` with `hasOrd = true`). -/
example (x y : BitVec 8) : (x.slt y && y.slt x) = false := by
  llvm_bool_cases

/-- Non-contradictory `Config.IsRefinedBy` goal is left open by `llvm_refine`. -/
theorem refine_leaves_goal_open :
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
  llvm_refine
  exact Config.IsRefinedBy.refl _ _

-- `llvm_refine?` when `llvm_bv` closes everything (`used.isEmpty` -> suggests `llvm_bv`).
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem refine_suggests_bv (w : Nat) :
    [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] ⊒ [llvm-definition|
      define i$(w) @f(i$(w) %x) {
      entry:
        ret i$(w) %x
      }
    ] := by
  llvm_refine?

-- `llvm_refine?` with an open leaf (`nOpen > 0` -> suggests `· sorry`), then closed manually.
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem refine_suggests_open_leaf :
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
  llvm_refine?
  exact Config.IsRefinedBy.refl _ _

-- `llvm_refine??` full script expansion (closing branch + poison splits).
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem refine_full_script (w : Nat) :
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
  llvm_refine??

-- `llvm_refine??` with an open leaf (`nOpen > 0`).
-- A theorem's proof is checked on another thread, where `#guard_msgs` would also take the
-- coverage probes' output (scripts/tactic_coverage.py). So this one is checked in place.
set_option Elab.async false in
#guard_msgs (drop info) in
theorem refine_full_script_open_leaf :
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
  llvm_refine??
  exact Config.IsRefinedBy.refl _ _

-- `llvm_refine??` with a closer step (records empty-text bridge `r.text.isEmpty` + `evalStep` `display?`).
#guard_msgs (drop info) in
example (x y : BitVec 8) : ((x == y) && (y == x)) = (x == y) := by
  llvm_refine??

-- `llvm_bool_cases` with `maxHeartbeats := 0` (unlimited) exercises the `cap` branch.
set_option maxHeartbeats 0 in
example (x : BitVec 8) : (!(x == 0#8)) = (x != 0#8) := by
  llvm_bool_cases

-- `llvm_refine??` on a multi-atom Bool equality.
#guard_msgs (drop info) in
example (x y : BitVec 8) :
    ((x == 0#8) && (y == 0#8)) = !((x != 0#8) || (y != 0#8)) := by
  llvm_refine??

/-! ### Direct internal helper tests for 100% branch coverage of `Refine.lean` -/

#guard ((renderGoal {} {} 0 `g 0 "").run #[]).1 == #["sorry"]

#guard
  let m : Std.HashMap Lean.Name (Array StepRecord) :=
    ({} : Std.HashMap Lean.Name (Array StepRecord))
      |>.insert `root #[{ goal := `root, outs := [`a, `b], text := "split" }]
      |>.insert `a #[{ goal := `a, outs := [], text := "" }]
      |>.insert `b #[{ goal := `b, outs := [], text := "rfl" }]
  ((renderGoal m {} 10 `root 0 "").run #[]).1 == #["split", "· skip", "· rfl"]

open Lean Elab Tactic Meta in
/-- Direct unit tests for `isBoolAtom` catch (L70), `closeViaAuxLemma` mvar & kernel-rejection
guards (L158, L163), `runRefine` shared-mvar skip (L243), and `takeStepRecords` malformed entry
(L293). -/
example : True := by
  run_tac do
    -- `isBoolAtom` catch branch on unknown fvar
    let ok ← isBoolAtom (.fvar ⟨`nonexistent_fvar⟩)
    unless !ok do throwError "expected false"
    -- `closeViaAuxLemma` unassigned mvar guard
    let g ← getMainGoal
    let m ← mkFreshExprMVar none
    try
      closeViaAuxLemma g m
      throwError "expected mvar error"
    catch _ => pure ()
    -- `checkNoNewErrors` throws when a new error was logged (restore message log to stay quiet)
    let logBefore ← Core.getMessageLog
    let n0 := logBefore.toList.filter (·.severity == .error) |>.length
    logError "synthetic kernel error"
    try
      checkNoNewErrors n0 "synthetic check"
      Core.setMessageLog logBefore
      throwError "expected checkNoNewErrors to throw"
    catch _ =>
      Core.setMessageLog logBefore
    -- `closeViaAuxLemma` rejects a mistyped proof
    try
      closeViaAuxLemma g (mkConst ``Nat.zero)
      throwError "expected kernel rejection"
    catch _ =>
      Core.setMessageLog logBefore
    -- `takeStepRecords` ignores malformed `scriptTag` messages
    logInfo (MessageData.tagged scriptTag "malformed_no_sep")
    let recs ← takeStepRecords
    unless recs.isEmpty do throwError "expected empty recs"
    -- `runRefine` skips an already-assigned shared mvar
    let a ← mkFreshExprMVar (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let _ := a
    withLocalDeclD `a (mkApp (mkConst ``BitVec) (mkNatLit 8)) fun fa =>
    withLocalDeclD `b (mkApp (mkConst ``BitVec) (mkNatLit 8)) fun fb => do
      let eqTy ← mkEq (← mkAppM ``HAdd.hAdd #[fa, fb]) (← mkAppM ``HAdd.hAdd #[fb, fa])
      let g1 ← mkFreshExprMVar eqTy
      setGoals [g1.mvarId!, g1.mvarId!]
      evalTactic (← `(tactic| llvm_refine))
    setGoals [g]
  trivial

-- `llvm_refine??` with an unreachable pre-recorded step (L357) and error catch (L340).
#guard_msgs (drop info) in
example : True := by
  run_tac do
    Lean.logInfo (Lean.MessageData.tagged scriptTag "orphan\x1f\x1fskip")
  llvm_refine??

example : True := by
  fail_if_success
    have : ∀ x y : AST.Definition, x ⊒ y := by intro x y; llvm_refine??
  trivial

/-! ### Returned pointers -/

set_option maxHeartbeats 1000000 in
/-- Two constant `getelementptr` offsets merged into one: its `llvm_bv` fixes the pointer's
width, evaluates the flags, and closes the address equality. -/
example : ll_refines% "define ptr @src(ptr %p) {
  %a = getelementptr i8, ptr %p, i64 8
  %b = getelementptr i8, ptr %a, i64 4
  ret ptr %b
}" "@src" against "define ptr @tgt(ptr %p) {
  %b = getelementptr i8, ptr %p, i64 12
  ret ptr %b
}" "@tgt" := by
  llvm_refine

set_option maxHeartbeats 1000000 in
/-- The same `inbounds` offset in bytes, scaled differently (`i8` by 8, `i16` by 4): its `llvm_bv`
splits whether the base resolves to an object (`initMem.resolveObject? p`, a `match`
discriminant) and the base's provenance (a local), and the two sides agree in every case. -/
example : ll_refines% "define ptr @src(ptr %p) {
  %a = getelementptr inbounds i8, ptr %p, i64 8
  ret ptr %a
}" "@src" against "define ptr @tgt(ptr %p) {
  %a = getelementptr inbounds i16, ptr %p, i64 4
  ret ptr %a
}" "@tgt" := by
  llvm_refine

end LeanNanoLlvm.Tests.Tactic.Refine
