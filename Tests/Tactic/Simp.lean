import LeanNanoLlvm.Refinement.Lemmas
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `llvm_simp`, `llvm_wf`, `llvm_step`

Focused context-and-goal unit tests for the three layered simplification tactics in
`LeanNanoLlvm/Tactic/Simp.lean`.
-/

namespace LeanNanoLlvm.Tests.Tactic.Simp

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `llvm_simp` (`simp_llvm`) -/

example (w : Nat) (y : PoisonOr (BitVec w)) :
    PoisonOr.IsRefinedBy PoisonOr.poison y := by
  llvm_simp

example (w : Nat) (x : BitVec w) :
    PoisonOr.IsRefinedBy (PoisonOr.value x) (PoisonOr.value x) := by
  llvm_simp

example (w : Nat) (x : BitVec w) (p : Prop) [Decidable p] :
    PoisonOr.IsRefinedBy (if p then PoisonOr.poison else PoisonOr.value x) (PoisonOr.value x) := by
  llvm_simp

example (w : Nat) (x : BitVec w) :
    RegisterValue.IsRefinedBy .id (.bv w (.value x)) (.bv w (.value x)) := by
  llvm_simp

example (w : Nat) (x : BitVec w) :
    evalIntBinaryScalarPure (.add false false) (.bv w (.value x)) (.bv w (.value 0#w)) =
      .ok (.bv w (.value x)) := by
  llvm_simp

example (w : Nat) (y : PoisonOr (BitVec w)) :
    evalIntBinaryScalarPure (.add false false) (.bv w .poison) (.bv w y) =
      .ok (.bv w .poison) := by
  llvm_simp

example (w : Nat) (x : BitVec w) :
    evalSelectPure (.bv 1 (.value 1#1)) (.bv w (.value x)) (.bv w .poison) =
      .ok (.bv w (.value x)) := by
  llvm_simp

example (w : Nat) (x : BitVec w) :
    evalSelectPure (.bv 1 (.value 0#1)) (.bv w .poison) (.bv w (.value x)) =
      .ok (.bv w (.value x)) := by
  llvm_simp

example (w : Nat) (x y : PoisonOr (BitVec w)) :
    evalSelectPure (.bv 1 .poison) (.bv w x) (.bv w y) = .ok (.bv w .poison) := by
  llvm_simp

/-- `llvm_simp [extra]` and `llvm_simp at h` location forms. -/
example (w : Nat) (x y : BitVec w) (h : PoisonOr.IsRefinedBy (PoisonOr.value x) (PoisonOr.value y)) :
    x = y := by
  llvm_simp at h
  exact h

example (a b : BitVec 8) (h : a = b) :
    PoisonOr.IsRefinedBy (PoisonOr.value a) (PoisonOr.value b) := by
  llvm_simp [h]

example (a b c : BitVec 8) (h1 : a = b)
    (h2 : PoisonOr.IsRefinedBy (PoisonOr.value a) (PoisonOr.value c)) :
    b = c := by
  llvm_simp [h1] at h2
  exact h2

/-- Negative: `llvm_simp` must not close an unprovable `BitVec` equality. -/
example : True := by
  fail_if_success
    have : ∀ x : BitVec 8,
        PoisonOr.IsRefinedBy (PoisonOr.value (x + 1#8)) (PoisonOr.value (x + 2#8)) := by
      intro x; llvm_simp; done
  trivial

/-! ### `llvm_wf` (`simp_wellform`) -/

example (x : PoisonOr (BitVec 32)) :
    RegisterValue.WellFormedFor (.int 32) (.bv 32 x) := by
  llvm_wf

example (f : FloatW .float) :
    RegisterValue.WellFormedFor (.float .float) (.float .float f) := by
  llvm_wf

example (p : PoisonOr Pointer) :
    RegisterValue.WellFormedFor (.ptr 0) (.ptr 0 p) := by
  llvm_wf

example (a b : PoisonOr (BitVec 8)) :
    RegisterValue.WellFormedFor (.vector 2 (.int 8))
      (.vector (.int 8) [.bv 8 a, .bv 8 b]) := by
  llvm_wf

example (x : PoisonOr (BitVec 32)) (p : PoisonOr Pointer) :
    RegisterValue.WellFormedForList [.int 32, .ptr 0] [.bv 32 x, .ptr 0 p] := by
  llvm_wf

/-- `llvm_wf [extra]` and `llvm_wf [extra] at h` forms. -/
example (w : Nat) (x : PoisonOr (BitVec 32)) (hw : w = 32) :
    RegisterValue.WellFormedFor (.int w) (.bv 32 x) := by
  llvm_wf [hw]

example (w : Nat) (x : PoisonOr (BitVec 8)) (hw : w = 32)
    (h : RegisterValue.WellFormedFor (.int w) (.bv 8 x)) : False := by
  llvm_wf [hw] at h

/-- `llvm_wf at h` simplifies a well-formedness hypothesis. -/
example (x : PoisonOr (BitVec 8)) (h : RegisterValue.WellFormedFor (.int 32) (.bv 8 x)) :
    False := by
  llvm_wf at h

/-- Negative: mismatched width fails `llvm_wf`. -/
example : True := by
  fail_if_success
    have : ∀ x : PoisonOr (BitVec 8), RegisterValue.WellFormedFor (.int 32) (.bv 8 x) := by
      intro x; llvm_wf; done
  trivial

/-! ### `llvm_step` (`simp_step`) -/

example (w : Nat) (x : PoisonOr (BitVec w)) :
    evalPureLeafExp? .default64LE .modern
      ((∅ : AssocMap AST.Identifier RegisterValue).insert (.local_id (.name "x")) (.bv w x))
      .empty (.int w) (.identifier (.local_id (.name "x"))) =
      some (.ok (.bv w x)) := by
  llvm_step

example :
    evalPureLeafExp? .default64LE .modern ∅ .empty (.int 32) (.int 42) =
      some (.ok (.bv 32 (.value 42#32))) := by
  llvm_step

example (w : Nat) :
    evalPureLeafExp? .default64LE .modern ∅ .empty (.int w) .poison =
      some (.ok (RegisterValue.poisonOf (.int w))) := by
  llvm_step

example :
    evalPureLeafExp? .default64LE .modern ∅ .empty (.int 1) (.bool true) =
      some (.ok (.bv 1 (.value 1#1))) := by
  llvm_step

/-- `llvm_step [extra]` and `llvm_step [extra] at h` forms. -/
example (n : Int) (hn : n = 42) :
    evalPureLeafExp? .default64LE .modern ∅ .empty (.int 32) (.int n) =
      some (.ok (.bv 32 (.value 42#32))) := by
  llvm_step [hn]

example (n : Int) (v : RegisterValue) (hn : n = 5)
    (h : evalPureLeafExp? .default64LE .modern ∅ .empty (.int 8) (.int n) = some (.ok v)) :
    v = .bv 8 (.value 5#8) := by
  llvm_step [hn] at h
  cases h
  rfl

/-- `llvm_step at h` simplifies a leaf-evaluation hypothesis. -/
example (v : RegisterValue)
    (h : evalPureLeafExp? .default64LE .modern ∅ .empty (.int 8) (.int 5) = some (.ok v)) :
    v = .bv 8 (.value 5#8) := by
  llvm_step at h
  cases h
  rfl

/-- Negative: looking up an unbound register cannot evaluate to `.ok`. -/
example : True := by
  fail_if_success
    have : ∃ v, evalPureLeafExp? .default64LE .modern ∅ .empty (.int 8)
        (.identifier (.local_id (.name "missing"))) = some (.ok v) := by
      refine ⟨_, ?_⟩
      llvm_step; done
  trivial

end LeanNanoLlvm.Tests.Tactic.Simp
