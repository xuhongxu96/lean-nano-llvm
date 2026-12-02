import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.AST.Syntax
import Tests.Refinement.Helpers

/-! Refinement tests: basic arithmetic, select, UB, poison, freeze, undef, floats, and transitivity. -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

/-! ### Basic Arithmetic, Reflexivity & Width-Generic Refinement (`i$(w)`) -/

open scoped LeanNanoLlvm.AST.Syntax in
def addDef : AST.Definition := [llvm-definition|
  define i8 @f(i8 %a, i8 %b) {
  entry:
    %x = add i8 %a, %b
    ret i8 %x
  }
]

theorem addDef_is_refined_by_itself : addDef ⊒ addDef :=
  Definition.IsRefinedBy.refl addDef

open scoped LeanNanoLlvm.AST.Syntax in
def retXDef (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    ret i$(w) %x
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def retAddX0Def (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f(i$(w) %x) {
  entry:
    %x = add i$(w) %x, 0
    ret i$(w) %x
  }
]

theorem ret_add_x_0_is_refined_by_ret_x_generic (w : Nat) :
    retAddX0Def w ⊒ retXDef w := by
  llvm_refine

theorem ret_add_x_0_is_refined_by_ret_x :
    retAddX0Def 8 ⊒ retXDef 8 :=
  ret_add_x_0_is_refined_by_ret_x_generic 8

/-! ### Select Non-Poison-Propagation Refinement -/

open scoped LeanNanoLlvm.AST.Syntax in
def retADef : AST.Definition := [llvm-definition|
  define i32 @f(i32 %a, i32 %b) {
  entry:
    ret i32 %a
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def selectTrueDef : AST.Definition := [llvm-definition|
  define i32 @f(i32 %a, i32 %b) {
  entry:
    %r = select i1 true, i32 %a, i32 %b
    ret i32 %r
  }
]

theorem ret_a_refines_select_true : selectTrueDef ⊒ retADef := by
  llvm_refine

/-! ### Immediate UB Refinement (UB Refines to Any Behavior) -/

open scoped LeanNanoLlvm.AST.Syntax in
def ret42Def : AST.Definition := [llvm-definition|
  define i8 @f(i8 %x) {
  entry:
    ret i8 42
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def udivZeroDef : AST.Definition := [llvm-definition|
  define i8 @f(i8 %x) {
  entry:
    %r = udiv i8 %x, 0
    ret i8 %r
  }
]

theorem ret_42_refines_udiv_by_zero : udivZeroDef ⊒ ret42Def := by
  llvm_refine

/-! ### Poison Refinement -/

open scoped LeanNanoLlvm.AST.Syntax in
def poisonDef : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    ret i8 poison
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def zeroDef : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    ret i8 0
  }
]

theorem zeroDef_det (cfg : SemanticsConfig) (initMem : MemoryState) :
    ∀ ev c', Step (initCallConfig cfg .default64LE initMem ∅ ∅ zeroDef []) ev c' ↔
      ev = none ∧ c' = .halted (.bv 8 (.value (0 : BitVec 8))) initMem := by
  intro ev c'
  rw [initCallConfig_0 cfg .default64LE initMem zeroDef rfl rfl rfl rfl]
  rw [Step.ret_top_leaf_iff rfl rfl rfl rfl (v := .bv 8 (.value (0 : BitVec 8))) (by simp [evalPureLeafExp?])]
  rfl

theorem poisonDef_det (cfg : SemanticsConfig) (initMem : MemoryState) (ext : ExtEnv := {}) :
    ∀ ev c', Step (initCallConfig cfg .default64LE initMem ∅ ∅ poisonDef [] ext) ev c' ↔
      ev = none ∧ c' = .halted (.bv 8 .poison) initMem := by
  intro ev c'
  rw [initCallConfig_0 cfg .default64LE initMem poisonDef rfl rfl rfl rfl]
  rw [Step.ret_top_leaf_iff rfl rfl rfl rfl (v := .bv 8 .poison) (by simp [evalPureLeafExp?, RegisterValue.poisonOf])]
  rfl

theorem poison_is_refined_by_zero : poisonDef ⊒ zeroDef := by
  llvm_refine

theorem zero_is_not_refined_by_poison : ¬ (zeroDef ⊒ poisonDef) := by
  rintro ⟨_, hbeh⟩
  have hinst := hbeh {} [] {} MemoryState.empty_wf
    (by llvm_wf [zeroDef]) ExtEnv.default_monotone rfl rfl
  have hZ := det_step_to_halted (zeroDef_det .modern {})
  have hP : Terminates (initCallConfig .modern .default64LE {} ∅ ∅ poisonDef [])
      [] (.bv 8 .poison) {} :=
    StarStep.step ((poisonDef_det .modern {} {} _ _).mpr ⟨rfl, rfl⟩) (StarStep.refl _)
  obtain ⟨trX, retX, memX, inj, _, hTermX, _, hvalRef, _⟩ := hinst.term_of_noAbort hZ.1 hP
  obtain ⟨rfl, rfl, rfl⟩ := hZ.2.2 _ _ _ hTermX
  simp [RegisterValue.IsRefinedBy] at hvalRef

/-! ### True Nondeterministic `freeze` Refinement -/

open scoped LeanNanoLlvm.AST.Syntax in
def freezePoisonDef : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    %r = freeze i8 poison
    ret i8 %r
  }
]

theorem zero_refines_freeze_poison : freezePoisonDef ⊒ zeroDef := by
  llvm_refine

theorem freeze_poison_refines_poison : poisonDef ⊒ freezePoisonDef := by
  llvm_refine

theorem freeze_poison_not_refines_zero : ¬ (zeroDef ⊒ freezePoisonDef) := by
  rintro ⟨_, hbeh⟩
  have hinst := hbeh {} [] {} MemoryState.empty_wf
    (by llvm_wf [zeroDef]) ExtEnv.default_monotone rfl (by decide +kernel)
  have hZ := det_step_to_halted (zeroDef_det .modern {})
  have hterm := fun trY vY mY (hT : Terminates _ trY vY mY) =>
    Config.IsRefinedBy.term_of_noAbort hZ.1 hinst hT
  have hTermY : Terminates (initCallConfig .modern .default64LE {} ∅ ∅ freezePoisonDef [])
      [] (.bv 8 (.value (1 : BitVec 8))) {} := by
    rw [initCallConfig_0 .modern .default64LE {} freezePoisonDef rfl rfl rfl rfl]
    exact StarStep.step (ev := none)
      (Step.instr rfl rfl
        (StepInstr.freeze_ok
          (EvalExp.leaf_ok (by simp [evalPureLeafExp?, RegisterValue.poisonOf]))
          (FreezeRel.bv_poison 8 (1 : BitVec 8) (by intro h; cases h))))
      (StarStep.step (ev := none)
        (Step.term rfl rfl rfl
          (StepTerm.ret_ok rfl
            (EvalExp.leaf_ok (by llvm_step; rfl))
            (StepRet.top_ok rfl (by llvm_step [freezePoisonDef]) rfl)))
        (StarStep.refl _))
  obtain ⟨trX, retX, memX, inj, _, hTermX, _, hvalRef, _⟩ := hterm [] _ {} hTermY
  obtain ⟨rfl, rfl, rfl⟩ := hZ.2.2 _ _ _ hTermX
  simp [RegisterValue.IsRefinedBy] at hvalRef

/-! ### Optional `undef` Refinement (Explicitly Enabled via `SemanticsConfig.withUndef`) -/

private theorem bitvec_double_eq_mul_two_generic {w : Nat} (b : BitVec w) :
    b + b = b * (2 : BitVec w) := by
  apply BitVec.eq_of_toFin_eq
  apply Fin.ext
  simp [Fin.val_add, Fin.val_mul, BitVec.toFin_ofNat]
  rw [← Nat.two_mul b.toNat, Nat.mul_comm]

private theorem bitvec_mul_two_ne_one_generic {w : Nat} (hpos : 0 < w) (b : BitVec w) :
    b * (2#w) ≠ 1#w := by
  intro h
  have hval :
      (((b * (2#w)).toFin : Fin (2 ^ w)) : Nat) =
        (((1#w).toFin : Fin (2 ^ w)) : Nat) := by
    simp_all
  simp [Fin.val_mul, BitVec.toFin_ofNat] at hval
  have hmod := congrArg (fun n => n % 2) hval
  have hright : (1 % 2 ^ w) % 2 = 1 := by
    cases w with
    | zero => cases Nat.not_lt_zero _ hpos
    | succ n => simp
  simp [hright] at hmod

theorem undefValRel_int_iff {dl cfg w v} :
    UndefValRel dl cfg (.int w) v ↔
      ∃ bv : BitVec w, v = .bv w (.value bv) ∧ (cfg.undefMode = .zero → bv = 0#w) := by
  constructor
  · intro hu
    cases hu with
    | int _ bits hz => exact ⟨bits, rfl, hz⟩
  · rintro ⟨bv, rfl, hz⟩
    exact UndefValRel.int w bv hz

open scoped LeanNanoLlvm.AST.Syntax in
def undefAddDefGeneric (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f() {
    entry:
      %x = add i$(w) undef, undef
      ret i$(w) %x
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def undefMul2DefGeneric (w : Nat) : AST.Definition := [llvm-definition|
  define i$(w) @f() {
    entry:
      %x = mul i$(w) undef, 2
      ret i$(w) %x
  }
]

abbrev undefAddDef : AST.Definition := undefAddDefGeneric 1
abbrev undefMul2Def : AST.Definition := undefMul2DefGeneric 1
abbrev undefAddDef8 : AST.Definition := undefAddDefGeneric 8
abbrev undefMul2Def8 : AST.Definition := undefMul2DefGeneric 8

private theorem step_mul_undef_2_inv (w : Nat) (initMem : MemoryState) :
    ∀ ev c', Step (initCallConfig .withUndef .default64LE initMem ∅ ∅ (undefMul2DefGeneric w) [] ext) ev c' →
      ev = none ∧ ∃ b : BitVec w,
        c' = .running {
          frames := [{
            defn := undefMul2DefGeneric w
            curBlock := .name "entry"
            remainingCode := []
            terminator := entryTerm (undefMul2DefGeneric w)
            registers := (∅ : AssocMap AST.Identifier RegisterValue).insert
              (.local_id (.name "x")) (.bv w (.value (b * BitVec.ofInt w 2)))
          }]
          memory := initMem
          config := .withUndef
          dataLayout := .default64LE
          ext := ext
        } := by
  intro ev c' hs
  rw [initCallConfig_0 .withUndef .default64LE initMem (undefMul2DefGeneric w) rfl rfl rfl rfl] at hs
  rw [Step.instr_iff rfl rfl] at hs
  cases hs with
  | intBinaryOp_e1_err he1 =>
    rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1
    obtain ⟨_, h, _⟩ := he1; cases h
  | intBinaryOp_e2_err he1 he2 =>
    rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1
    obtain ⟨_, h1, _⟩ := he1; cases h1
    rw [EvalExp.leaf_iff (v := .bv w (.value (BitVec.ofInt w 2))) (by simp [evalPureLeafExp?])] at he2
    cases he2
  | intBinaryOp_eval_err he1 he2 hbin =>
    rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1
    obtain ⟨v1, h1, hu1⟩ := he1; cases h1
    obtain ⟨b, rfl, _⟩ := undefValRel_int_iff.mp hu1
    rw [EvalExp.leaf_iff (v := .bv w (.value (BitVec.ofInt w 2))) (by simp [evalPureLeafExp?])] at he2
    cases he2
    llvm_simp at hbin
  | intBinaryOp_ok he1 he2 hbin =>
    rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1
    obtain ⟨v1, h1, hu1⟩ := he1; cases h1
    obtain ⟨b, rfl, _⟩ := undefValRel_int_iff.mp hu1
    rw [EvalExp.leaf_iff (v := .bv w (.value (BitVec.ofInt w 2))) (by simp [evalPureLeafExp?])] at he2
    cases he2
    llvm_simp at hbin
    subst hbin
    exact ⟨rfl, b, rfl⟩

private theorem step_mul_undef_2_ret (w : Nat) (initMem : MemoryState) (b : BitVec w) :
    ∀ ev c',
      Step (.running {
        frames := [{
          defn := undefMul2DefGeneric w
          curBlock := .name "entry"
          remainingCode := []
          terminator := entryTerm (undefMul2DefGeneric w)
          registers := (∅ : AssocMap AST.Identifier RegisterValue).insert
            (.local_id (.name "x")) (.bv w (.value (b * BitVec.ofInt w 2)))
        }]
        memory := initMem
        config := .withUndef
        dataLayout := .default64LE
        ext := ext
      }) ev c' ↔
      ev = none ∧ c' = .halted (.bv w (.value (b * BitVec.ofInt w 2))) initMem := by
  intro ev c'
  rw [Step.ret_top_leaf_iff rfl rfl rfl rfl
    (v := .bv w (.value (b * BitVec.ofInt w 2)))
    (by llvm_step)]
  rfl

theorem undef_add_is_refined_by_undef_mul2_generic (w : Nat) :
    undefAddDefGeneric w ⊒[SemanticsConfig.withUndef] undefMul2DefGeneric w := by
  refine ⟨rfl, ?_⟩
  intro initMem args ext _ hargs _hmono _hptrw _hids
  cases args with
  | cons _ _ =>
    llvm_wf [undefAddDefGeneric] at hargs
  | nil =>
    have hstep1 := step_mul_undef_2_inv (ext := ext) w initMem
    refine Config.IsRefinedBy.of_no_diverge' ?_ ?_ ?_
    · intro t ht
      refine absurd ht.canAbort ?_
      rintro (⟨tr, msg, hstar⟩ | ⟨tr, err, hstar⟩)
      · cases hstar with
        | step hs hrest =>
          obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
          exact (det_step_to_halted (step_mul_undef_2_ret w initMem b)).1 (Or.inl ⟨_, msg, hrest⟩)
      · cases hstar with
        | step hs hrest =>
          obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
          exact (det_step_to_halted (step_mul_undef_2_ret w initMem b)).1 (Or.inr ⟨_, err, hrest⟩)
    · intro trY retY memY htY
      cases htY with
      | step hs hrest =>
        obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
        obtain ⟨rfl, rfl, hmemEq⟩ := (det_step_to_halted (step_mul_undef_2_ret w initMem b)).2.2 _ _ _ hrest
        rw [hmemEq]
        have hmulEq : b + b = b * BitVec.ofInt w 2 := by
          simpa using bitvec_double_eq_mul_two_generic b
        have hTermX : Terminates (initCallConfig .withUndef .default64LE initMem ∅ ∅ (undefAddDefGeneric w) [] ext)
            [] (.bv w (.value (b * BitVec.ofInt w 2))) initMem := by
          rw [← hmulEq, initCallConfig_0 .withUndef .default64LE initMem (undefAddDefGeneric w) rfl rfl rfl rfl]
          refine StarStep.step (ev := none)
            (Step.instr rfl rfl (StepInstr.intBinaryOp_ok
              (EvalExp.undef_ok rfl (UndefValRel.int w b (by intro h; cases h)))
              (EvalExp.undef_ok rfl (UndefValRel.int w b (by intro h; cases h)))
              (by llvm_simp; rfl)))
            (StarStep.step (ev := none)
              (Step.term rfl rfl rfl
                (StepTerm.ret_ok rfl
                  (EvalExp.leaf_ok (by llvm_step; rfl))
                  (StepRet.top_ok rfl (by llvm_step [undefAddDefGeneric]) rfl)))
              (StarStep.refl _))
        exact Or.inl ⟨[], .bv w (.value (b * BitVec.ofInt w 2)), initMem, .id,
          MemoryInjection.id_idOn _, hTermX, trivial,
          RegisterValue.IsRefinedBy.refl _, MemoryState.IsRefinedBy.refl _ _⟩
    · intro hdiv
      obtain ⟨ev, c1, hs, hdiv1⟩ := Diverges.step_inv hdiv
      obtain ⟨rfl, b, rfl⟩ := hstep1 ev c1 hs
      exact False.elim ((det_step_to_halted (step_mul_undef_2_ret w initMem b)).2.1 hdiv1)

theorem undef_mul2_is_not_refined_by_undef_add_generic (w : Nat) (hpos : 0 < w) :
    ¬ (undefMul2DefGeneric w ⊒[SemanticsConfig.withUndef] undefAddDefGeneric w) := by
  rintro ⟨_, hbeh⟩
  have hstep1 := step_mul_undef_2_inv (ext := {}) w {}
  have hinst := hbeh {} [] {} MemoryState.empty_wf
    (by llvm_wf [undefMul2DefGeneric]) ExtEnv.default_monotone rfl rfl
  have hnoab : ¬ CanAbort (initCallConfig .withUndef .default64LE {} ∅ ∅ (undefMul2DefGeneric w) []) := by
    rintro (⟨tr, msg, hstar⟩ | ⟨tr, err, hstar⟩)
    · cases hstar with
      | step hs hrest =>
        obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
        exact (det_step_to_halted (step_mul_undef_2_ret w {} b)).1 (Or.inl ⟨_, msg, hrest⟩)
    · cases hstar with
      | step hs hrest =>
        obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
        exact (det_step_to_halted (step_mul_undef_2_ret w {} b)).1 (Or.inr ⟨_, err, hrest⟩)
  have hTermY : Terminates (initCallConfig .withUndef .default64LE {} ∅ ∅ (undefAddDefGeneric w) [])
      [] (.bv w (.value (1#w))) {} := by
    rw [initCallConfig_0 .withUndef .default64LE {} (undefAddDefGeneric w) rfl rfl rfl rfl]
    refine StarStep.step (ev := none)
      (Step.instr rfl rfl (StepInstr.intBinaryOp_ok
        (EvalExp.undef_ok rfl (UndefValRel.int w (1#w) (by intro h; cases h)))
        (EvalExp.undef_ok rfl (UndefValRel.int w (0#w) (by intro h; cases h)))
        (by llvm_simp; rfl)))
      (StarStep.step (ev := none)
        (Step.term rfl rfl rfl
          (StepTerm.ret_ok rfl
            (EvalExp.leaf_ok (by llvm_step; rfl))
            (StepRet.top_ok rfl (by llvm_step [undefAddDefGeneric]) rfl)))
        (StarStep.refl _))
  obtain ⟨trX, retX, memX, inj, _, hTermX, _, hvalRef, _⟩ := hinst.term_of_noAbort hnoab hTermY
  cases hTermX with
  | step hs hrest =>
    obtain ⟨rfl, b, rfl⟩ := hstep1 _ _ hs
    obtain ⟨rfl, rfl, rfl⟩ := (det_step_to_halted (step_mul_undef_2_ret w {} b)).2.2 _ _ _ hrest
    simp [RegisterValue.IsRefinedBy] at hvalRef
    exact bitvec_mul_two_ne_one_generic hpos b (by simpa using hvalRef)

theorem undef_add_is_refined_by_undef_mul2 :
    undefAddDef ⊒[SemanticsConfig.withUndef] undefMul2Def :=
  undef_add_is_refined_by_undef_mul2_generic 1

theorem undef_mul2_is_not_refined_by_undef_add :
    ¬ (undefMul2Def ⊒[SemanticsConfig.withUndef] undefAddDef) :=
  undef_mul2_is_not_refined_by_undef_add_generic 1 (by omega)

theorem undef_add_is_refined_by_undef_mul2_i8 :
    undefAddDef8 ⊒[SemanticsConfig.withUndef] undefMul2Def8 :=
  undef_add_is_refined_by_undef_mul2_generic 8

theorem undef_mul2_is_not_refined_by_undef_add_i8 :
    ¬ (undefMul2Def8 ⊒[SemanticsConfig.withUndef] undefAddDef8) :=
  undef_mul2_is_not_refined_by_undef_add_generic 8 (by omega)

/-! ### IEEE-754 Floating-Point Refinement (`fneg (fneg %x)` & Fast-Math Flags) -/

open scoped LeanNanoLlvm.AST.Syntax in
def idFloatDef : AST.Definition := [llvm-definition|
  define float @f(float %x) {
  entry:
    ret float %x
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def fnegFnegDef : AST.Definition := [llvm-definition|
  define float @f(float %x) {
  entry:
    %y = fneg float %x
    %z = fneg float %y
    ret float %z
  }
]

theorem fneg_fneg_is_refined_by_id : fnegFnegDef ⊒ idFloatDef := by
  llvm_refine

private theorem handleDenormal_ieee (x : IEEEFloat FloatFormat.single) (b1 b2 : Bool) :
    handleDenormal .ieee b1 b2 x = x := rfl

private theorem evalFloatBinary_fadd_refines_nnan (va vb : FloatW .float) (o : OracleState) :
    ∃ (rt rs : FloatW .float) (o1 o2 : OracleState),
      evalFloatBinaryExec .modern (.fadd {}) (.float .float) (.float .float va) (.float .float vb) o =
        .ok (.float .float rt, o1) ∧
      evalFloatBinaryExec .modern (.fadd { «nnan» := true }) (.float .float) (.float .float va) (.float .float vb) o =
        .ok (.float .float rs, o2) ∧
      RegisterValue.IsRefinedBy .id (.float .float rs) (.float .float rt) := by
  have hinV : ∀ (x : IEEEFloat FloatFormat.single) (o0 : OracleState), x.isNaN = false →
      fmfIn { «nnan» := true } x o0 = (.value x, o0) := by
    intro x o0 hx; unfold fmfIn; simp only [hx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hinP : ∀ (x : IEEEFloat FloatFormat.single) (o0 : OracleState), x.isNaN = true →
      fmfIn { «nnan» := true } x o0 = (.poison, o0) := by
    intro x o0 hx; unfold fmfIn; simp only [hx, Bool.and_true, ↓reduceIte]
  have hpoisonL : ∀ (t : FloatW .float), RegisterValue.IsRefinedBy .id (.float .float .poison) (.float .float t) := by
    intro t; simp [RegisterValue.IsRefinedBy]
  unfold evalFloatBinaryExec
  dsimp only [↓reduceDIte]
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩
  cases va using PoisonOr.casesOn' with
  | poison => exact hpoisonL _
  | value fa =>
    cases vb using PoisonOr.casesOn' with
    | poison => exact hpoisonL _
    | value fb =>
      by_cases ha : fa.isNaN = true
      · simp only [evalFloatBinaryOp, hinP fa o ha]; exact hpoisonL _
      · have ha' : fa.isNaN = false := Bool.eq_false_iff.mpr ha
        by_cases hb : fb.isNaN = true
        · simp only [evalFloatBinaryOp, hinV fa o ha', hinP fb o hb]; exact hpoisonL _
        · have hb' : fb.isNaN = false := Bool.eq_false_iff.mpr hb
          simp only [evalFloatBinaryOp, fmfIn_none, hinV fa o ha', hinV fb o hb',
            SemanticsConfig.modern, SemanticsConfig.denormalModeFmt, denormIn_ieee_fst, handleDenormal_ieee]
          by_cases hr : (IEEEFloat.add RoundingMode.RNE fa fb).isNaN = true
          · simp only [handleFMF, hr, Bool.and_true, ↓reduceIte]; exact hpoisonL _
          · have hr' := Bool.eq_false_iff.mpr hr
            simp only [handleFMF, hr', Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              nanPropagate_not_nan _ _ _ _ hr']
            exact RegisterValue.IsRefinedBy.refl _

open scoped LeanNanoLlvm.AST.Syntax in
def faddDef : AST.Definition := [llvm-definition|
  define float @f(float %a, float %b) {
  entry:
    %r = fadd float %a, %b
    ret float %r
  }
]

open scoped LeanNanoLlvm.AST.Syntax in
def faddNnanDef : AST.Definition := [llvm-definition|
  define float @f(float %a, float %b) {
  entry:
    %r = fadd nnan float %a, %b
    ret float %r
  }
]

theorem fadd_refines_fadd_nnan : faddNnanDef ⊒ faddDef := by
  refine ⟨rfl, ?_⟩
  intro initMem args ext _ hargs _hmono _hptrw _hids
  rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · llvm_wf [faddNnanDef] at hargs
  · llvm_wf [faddNnanDef] at hargs
  · cases a <;> cases b <;>
      llvm_wf [faddNnanDef] at hargs
    rcases hargs with ⟨rfl, rfl⟩
    rename_i va vb
    have hba : (AST.Identifier.local_id (.name "b") == AST.Identifier.local_id (.name "a")) = false := rfl
    have hstep1 : ∀ ev c',
        Step (initCallConfig .modern .default64LE initMem ∅ ∅ faddDef [.float .float va, .float .float vb] ext) ev c' →
        ev = none ∧ ∃ (o : OracleState) (rt rs : FloatW .float) (o2 : OracleState),
          evalFloatBinaryExec .modern (.fadd { «nnan» := true }) (.float .float)
            (.float .float va) (.float .float vb) o = .ok (.float .float rs, o2) ∧
          RegisterValue.IsRefinedBy .id (.float .float rs) (.float .float rt) ∧
          c' = .running {
            frames := [{
              defn := faddDef
              curBlock := .name "entry"
              remainingCode := []
              terminator := entryTerm faddDef
              registers := (((∅ : AssocMap AST.Identifier RegisterValue).insert
                (.local_id (.name "a")) (.float .float va)).insert
                (.local_id (.name "b")) (.float .float vb)).insert
                (.local_id (.name "r")) (.float .float rt)
            }]
            memory := initMem
            config := .modern
            dataLayout := .default64LE
            ext := ext
          } := by
      intro ev c' hs
      rw [initCallConfig_2 .modern .default64LE initMem faddDef
            rfl (Or.inl rfl) rfl rfl rfl rfl rfl] at hs
      rw [Step.instr_iff rfl rfl] at hs
      have haLeaf : evalPureLeafExp? .default64LE .modern
          (((∅ : AssocMap AST.Identifier RegisterValue).insert
            (.local_id (.name "a")) (.float .float va)).insert
            (.local_id (.name "b")) (.float .float vb))
          initMem (.float .float) (.identifier (.local_id (.name "a"))) =
          some (.ok (.float .float va)) := by
        simp [evalPureLeafExp?, AssocMap.get?_insert, hba]
      have hbLeaf : evalPureLeafExp? .default64LE .modern
          (((∅ : AssocMap AST.Identifier RegisterValue).insert
            (.local_id (.name "a")) (.float .float va)).insert
            (.local_id (.name "b")) (.float .float vb))
          initMem (.float .float) (.identifier (.local_id (.name "b"))) =
          some (.ok (.float .float vb)) := by
        simp [evalPureLeafExp?, AssocMap.get?_insert]
      cases hs with
      | floatBinaryOp_e1_err he1 => rw [EvalExp.leaf_iff haLeaf] at he1; cases he1
      | floatBinaryOp_e2_err he1 he2 =>
        rw [EvalExp.leaf_iff haLeaf] at he1; cases he1
        rw [EvalExp.leaf_iff hbLeaf] at he2; cases he2
      | floatBinaryOp_eval_err he1 he2 hf =>
        rw [EvalExp.leaf_iff haLeaf] at he1; cases he1
        rw [EvalExp.leaf_iff hbLeaf] at he2; cases he2
        obtain ⟨o, ho⟩ := hf
        dsimp only [frameDenormalCfg, faddDef] at ho
        obtain ⟨rt, rs, o1, o2, hok, _, _⟩ := evalFloatBinary_fadd_refines_nnan va vb o
        rw [hok] at ho; cases ho
      | floatBinaryOp_ok he1 he2 hf =>
        rw [EvalExp.leaf_iff haLeaf] at he1; cases he1
        rw [EvalExp.leaf_iff hbLeaf] at he2; cases he2
        obtain ⟨o, o1', ho⟩ := hf
        dsimp only [frameDenormalCfg, faddDef] at ho
        obtain ⟨rt, rs, o1, o2, hok, hokS, href⟩ := evalFloatBinary_fadd_refines_nnan va vb o
        rw [hok] at ho; cases ho
        exact ⟨rfl, o, rt, rs, o2, hokS, href, rfl⟩
    have hstep2 : ∀ (rt : FloatW .float) ev c',
        Step (.running {
          frames := [{
            defn := faddDef
            curBlock := .name "entry"
            remainingCode := []
            terminator := entryTerm faddDef
            registers := (((∅ : AssocMap AST.Identifier RegisterValue).insert
              (.local_id (.name "a")) (.float .float va)).insert
              (.local_id (.name "b")) (.float .float vb)).insert
              (.local_id (.name "r")) (.float .float rt)
          }]
          memory := initMem
          config := .modern
          dataLayout := .default64LE
          ext := ext
        }) ev c' ↔
        ev = none ∧ c' = .halted (.float .float rt) initMem := by
      intro rt ev c'
      rw [Step.ret_top_leaf_iff rfl rfl rfl rfl
        (v := .float .float rt) (by llvm_step)]
      rfl
    refine Config.IsRefinedBy.of_no_diverge' ?_ ?_ ?_
    · intro t ht
      refine absurd ht.canAbort ?_
      rintro (⟨tr, msg, hstar⟩ | ⟨tr, err, hstar⟩)
      · cases hstar with
        | step hs hrest =>
          obtain ⟨rfl, _, rt, _, _, _, _, rfl⟩ := hstep1 _ _ hs
          exact (det_step_to_halted (hstep2 rt)).1 (Or.inl ⟨_, msg, hrest⟩)
      · cases hstar with
        | step hs hrest =>
          obtain ⟨rfl, _, rt, _, _, _, _, rfl⟩ := hstep1 _ _ hs
          exact (det_step_to_halted (hstep2 rt)).1 (Or.inr ⟨_, err, hrest⟩)
    · intro trY retY memY htY
      cases htY with
      | step hs hrest =>
        obtain ⟨rfl, o, rt, rs, o2, hokS, href, rfl⟩ := hstep1 _ _ hs
        obtain ⟨rfl, rfl, hmemEq⟩ := (det_step_to_halted (hstep2 rt)).2.2 _ _ _ hrest
        rw [hmemEq]
        have hTermX : Terminates (initCallConfig .modern .default64LE initMem ∅ ∅ faddNnanDef [.float .float va, .float .float vb] ext)
            [] (.float .float rs) initMem := by
          rw [initCallConfig_2 .modern .default64LE initMem faddNnanDef
                rfl (Or.inl rfl) rfl rfl rfl rfl rfl]
          exact StarStep.step (ev := none)
            (Step.instr rfl rfl (StepInstr.floatBinaryOp_ok
              (EvalExp.leaf_ok (by llvm_step [hba]))
              (EvalExp.leaf_ok (by llvm_step))
              ⟨o, o2, hokS⟩))
            (StarStep.step (ev := none)
              (Step.term rfl rfl rfl
                (StepTerm.ret_ok rfl
                  (EvalExp.leaf_ok (by llvm_step; rfl))
                  (StepRet.top_ok rfl (by llvm_step [faddNnanDef]) rfl)))
              (StarStep.refl _))
        exact Or.inl ⟨[], .float .float rs, initMem, .id,
          MemoryInjection.id_idOn _, hTermX,
          trivial, href, MemoryState.IsRefinedBy.refl _ _⟩
    · intro hdiv
      obtain ⟨ev, c1, hs, hdiv1⟩ := Diverges.step_inv hdiv
      obtain ⟨rfl, _, rt, _, _, _, _, rfl⟩ := hstep1 ev c1 hs
      exact False.elim ((det_step_to_halted (hstep2 rt)).2.1 hdiv1)
  · llvm_wf [faddNnanDef] at hargs

/-! ### Transitivity Chaining via Lean Core `Trans` (`calc`) -/

/-- Chaining `poisonDef ⊒ freezePoisonDef ⊒ zeroDef` using a native Lean `calc` block. -/
theorem zero_refines_poison_via_calc : poisonDef ⊒ zeroDef :=
  calc
    poisonDef ⊒ freezePoisonDef := freeze_poison_refines_poison
    _         ⊒ zeroDef         := zero_refines_freeze_poison

/-- Config-explicit transitivity chaining under `SemanticsConfig.withUndef`. -/
theorem undef_mul2_refines_poison_via_trans :
    poisonDef ⊒[SemanticsConfig.withUndef] undefMul2Def8 := by
  have hAddRefPoison : poisonDef ⊒[SemanticsConfig.withUndef] undefAddDef8 := by
    refine ⟨rfl, ?_⟩
    intro initMem args ext _ hargs _hmono _hptrw _hids
    cases args with
    | cons _ _ => llvm_wf [poisonDef] at hargs
    | nil =>
      have hstep1 : ∀ ev c',
          Step (initCallConfig .withUndef .default64LE initMem ∅ ∅ undefAddDef8 [] ext) ev c' →
          ev = none ∧ ∃ b1 b2 : BitVec 8,
            c' = .running {
              frames := [{
                defn := undefAddDef8
                curBlock := .name "entry"
                remainingCode := []
                terminator := entryTerm undefAddDef8
                registers := (∅ : AssocMap AST.Identifier RegisterValue).insert
                  (.local_id (.name "x")) (.bv 8 (.value (b1 + b2)))
              }]
              memory := initMem
              config := .withUndef
              dataLayout := .default64LE
              ext := ext
            } := by
        intro ev c' hs
        rw [initCallConfig_0 .withUndef .default64LE initMem undefAddDef8 rfl rfl rfl rfl] at hs
        rw [Step.instr_iff rfl rfl] at hs
        cases hs with
        | intBinaryOp_e1_err he1 =>
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1; obtain ⟨_, h, _⟩ := he1; cases h
        | intBinaryOp_e2_err he1 he2 =>
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1; obtain ⟨_, h1, _⟩ := he1; cases h1
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he2; obtain ⟨_, h2, _⟩ := he2; cases h2
        | intBinaryOp_eval_err he1 he2 hbin =>
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1; obtain ⟨_, h1, hu1⟩ := he1; cases h1
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he2; obtain ⟨_, h2, hu2⟩ := he2; cases h2
          obtain ⟨b1, rfl, _⟩ := undefValRel_int_iff.mp hu1
          obtain ⟨b2, rfl, _⟩ := undefValRel_int_iff.mp hu2
          llvm_simp at hbin
        | intBinaryOp_ok he1 he2 hbin =>
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he1; obtain ⟨_, h1, hu1⟩ := he1; cases h1
          rw [EvalExp.undef_iff (by rfl) (by rfl)] at he2; obtain ⟨_, h2, hu2⟩ := he2; cases h2
          obtain ⟨b1, rfl, _⟩ := undefValRel_int_iff.mp hu1
          obtain ⟨b2, rfl, _⟩ := undefValRel_int_iff.mp hu2
          llvm_simp at hbin
          subst hbin
          exact ⟨rfl, b1, b2, rfl⟩
      have hstep2 : ∀ (b1 b2 : BitVec 8) ev c',
          Step (.running {
            frames := [{
              defn := undefAddDef8
              curBlock := .name "entry"
              remainingCode := []
              terminator := entryTerm undefAddDef8
              registers := (∅ : AssocMap AST.Identifier RegisterValue).insert
                (.local_id (.name "x")) (.bv 8 (.value (b1 + b2)))
            }]
            memory := initMem
            config := .withUndef
            dataLayout := .default64LE
            ext := ext
          }) ev c' ↔
          ev = none ∧ c' = .halted (.bv 8 (.value (b1 + b2))) initMem := by
        intro b1 b2 ev c'
        rw [Step.ret_top_leaf_iff rfl rfl rfl rfl
              (v := .bv 8 (.value (b1 + b2))) (by llvm_step)]
        simp only [freeAllocaList, applyRetFMFAndAttrsPure, undefAddDef8]
        rfl
      refine Config.IsRefinedBy.of_no_diverge' ?_ ?_ ?_
      · intro t ht
        refine absurd ht.canAbort ?_
        rintro (⟨tr, msg, hstar⟩ | ⟨tr, err, hstar⟩)
        · cases hstar with
          | step hs hrest =>
            obtain ⟨rfl, b1, b2, rfl⟩ := hstep1 _ _ hs
            exact (det_step_to_halted (hstep2 b1 b2)).1 (Or.inl ⟨_, msg, hrest⟩)
        · cases hstar with
          | step hs hrest =>
            obtain ⟨rfl, b1, b2, rfl⟩ := hstep1 _ _ hs
            exact (det_step_to_halted (hstep2 b1 b2)).1 (Or.inr ⟨_, err, hrest⟩)
      · intro trY retY memY htY
        cases htY with
        | step hs hrest =>
          obtain ⟨rfl, b1, b2, rfl⟩ := hstep1 _ _ hs
          obtain ⟨rfl, rfl, hmemEq⟩ := (det_step_to_halted (hstep2 b1 b2)).2.2 _ _ _ hrest
          rw [hmemEq]
          have hP : Terminates (initCallConfig .withUndef .default64LE initMem ∅ ∅ poisonDef [] ext)
              [] (.bv 8 .poison) initMem :=
            StarStep.step (ev := none) ((poisonDef_det .withUndef initMem ext _ _).mpr ⟨rfl, rfl⟩) (StarStep.refl _)
          exact Or.inl ⟨[], .bv 8 .poison, initMem, .id,
            MemoryInjection.id_idOn _, hP,
            trivial, rfl, MemoryState.IsRefinedBy.refl _ _⟩
      · intro hdiv
        obtain ⟨ev, c1, hs, hdiv1⟩ := Diverges.step_inv hdiv
        obtain ⟨rfl, b1, b2, rfl⟩ := hstep1 ev c1 hs
        exact False.elim ((det_step_to_halted (hstep2 b1 b2)).2.1 hdiv1)
  exact Definition.IsRefinedByWith.trans hAddRefPoison undef_add_is_refined_by_undef_mul2_i8

end LeanNanoLlvm.Refinement
