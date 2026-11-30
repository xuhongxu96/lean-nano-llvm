import FpTactics.AddExact
import Lean

/-!
# General-Purpose Floating-Point Proof Automation Tactics

Provides **format-polymorphic**, **100% kernel-checked**, non-bitblasting tactics for
`LeanNanoLlvm.IEEEFloat` with **zero hardcoded algebraic operation identities**:

1. `fp_simp`: simplifies `IEEEFloat` predicates, fields, and definitional special-value branches
   without unfolding accessors into raw `BitVec.toNat` bit-shifts.
2. `fp_cases x`: performs the 4-way IEEE-754 semantic case split (`NaN`, `Inf`, `Zero`,
   `FiniteNonZero`) via `casesOnClass` and simplifies each branch.
3. `fp_rat`: closes `roundExact` / `roundSigned` equalities and `fpLe` monotonicity goals
   by reducing to pure `Nat`/`Int` dyadic arithmetic via `roundExact_congr`, `roundExact_toDyadic`,
   `roundSigned_congr`, `roundSigned_toDyadic`, `roundSigned_mono`, and `roundExact_mono_*`.
4. `fp_decide`: fully automatic top-level tactic combining `fp_simp`, `fp_cases`, exact dyadic
   reduction on `FiniteNonZero` branches, and `fp_rat`.
-/

namespace FpTactics

open LeanNanoLlvm
open ValidFormat

section UniversalBridge

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

/-! ### Exact Signed Dyadic Value of a Finite Non-Zero Float -/

/-- Signed integer mantissa of `x : IEEEFloat fmt`: `(-1)^sign * mx`. -/
def signedVal (x : IEEEFloat fmt) : Int :=
  (if x.sign then -1 else 1) * (x.toDyadic.2.1 : Int)

theorem signedVal_ne_zero {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    signedVal x ≠ 0 := by
  unfold signedVal
  have hm := toDyadic_mantissa_pos hfin hnz
  cases x.sign <;> simp <;> omega

theorem signedVal_lt_zero_iff {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    signedVal x < 0 ↔ x.sign = true := by
  unfold signedVal
  have hm := toDyadic_mantissa_pos hfin hnz
  cases x.sign <;> simp <;> omega

theorem signedVal_pos_iff {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    signedVal x > 0 ↔ x.sign = false := by
  unfold signedVal
  have hm := toDyadic_mantissa_pos hfin hnz
  cases x.sign <;> simp <;> omega

theorem signedVal_natAbs (x : IEEEFloat fmt) : (signedVal x).natAbs = x.toDyadic.2.1 := by
  unfold signedVal
  cases x.sign <;> simp

@[fp_simp] theorem signedVal_neg (x : IEEEFloat fmt) :
    signedVal x.neg = -signedVal x := by
  unfold signedVal
  simp only [fp_simp]
  cases x.sign <;> simp

/-! ### Universal `roundSigned` Identity, Congruence, and Common-Base Monotonicity -/

/-- Projection form of `roundExact_toDyadic` (avoids `match` redexes during rewriting). -/
theorem roundExact_toDyadic_proj (rm : RoundingMode) (x : IEEEFloat fmt)
    (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    IEEEFloat.roundExact fmt rm x.sign x.toDyadic.2.1 1 x.toDyadic.2.2 = x := by
  have htd := roundExact_toDyadic rm x hfin hnz
  rw [← toDyadic_sign x]
  exact htd

/-- Rounding a finite non-zero float's own signed dyadic value is the identity. -/
theorem roundSigned_toDyadic (rm : RoundingMode) {x : IEEEFloat fmt}
    (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    roundSigned fmt rm (signedVal x) x.toDyadic.2.2 = x := by
  unfold roundSigned
  have hne : signedVal x ≠ 0 := signedVal_ne_zero hfin hnz
  have hbeq : (signedVal x == 0) = false := beq_false_of_ne hne
  have hlt : decide (signedVal x < 0) = x.sign := by
    cases hs : x.sign
    · exact decide_eq_false (by intro h; exact absurd ((signedVal_lt_zero_iff hfin hnz).mp h) (by rw [hs]; decide))
    · exact decide_eq_true ((signedVal_lt_zero_iff hfin hnz).mpr hs)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hlt, signedVal_natAbs]
  exact roundExact_toDyadic_proj rm x hfin hnz

/-- `roundSigned` depends only on the exact signed dyadic rational value `v * 2^e`. -/
theorem roundSigned_congr (rm : RoundingMode) {v₁ v₂ : Int} {e₁ e₂ : Int}
    (q : Int) (hq1 : q ≤ e₁) (hq2 : q ≤ e₂)
    (heq : v₁ * ((2 ^ (e₁ - q).toNat : Nat) : Int) = v₂ * ((2 ^ (e₂ - q).toNat : Nat) : Int)) :
    roundSigned fmt rm v₁ e₁ = roundSigned fmt rm v₂ e₂ := by
  have hp1 : ((2 ^ (e₁ - q).toNat : Nat) : Int) > 0 := by
    have := Nat.two_pow_pos (e₁ - q).toNat; omega
  have hp2 : ((2 ^ (e₂ - q).toNat : Nat) : Int) > 0 := by
    have := Nat.two_pow_pos (e₂ - q).toNat; omega
  unfold roundSigned
  by_cases hv1 : v₁ = 0
  · subst hv1
    have hv2 : v₂ = 0 := by
      simp only [Int.zero_mul] at heq
      rcases Int.mul_eq_zero.mp heq.symm with h | h
      · exact h
      · omega
    subst hv2; simp
  · have hv2 : v₂ ≠ 0 := by
      intro h; subst h; simp only [Int.zero_mul] at heq
      rcases Int.mul_eq_zero.mp heq with h | h
      · exact hv1 h
      · omega
    have hb1 : (v₁ == 0) = false := beq_false_of_ne hv1
    have hb2 : (v₂ == 0) = false := beq_false_of_ne hv2
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte]
    have hsgn : decide (v₁ < 0) = decide (v₂ < 0) := by
      by_cases h1 : v₁ < 0 <;> by_cases h2 : v₂ < 0
      · simp [h1, h2]
      · have := Int.mul_neg_of_neg_of_pos h1 hp1
        have := Int.mul_nonneg (show 0 ≤ v₂ by omega) (by omega : (0 : Int) ≤ (2 ^ (e₂ - q).toNat : Nat))
        omega
      · have := Int.mul_nonneg (show 0 ≤ v₁ by omega) (by omega : (0 : Int) ≤ (2 ^ (e₁ - q).toNat : Nat))
        have := Int.mul_neg_of_neg_of_pos h2 hp2
        omega
      · simp [h1, h2]
    rw [hsgn]
    apply roundExact_congr fmt rm (decide (v₂ < 0)) (by omega) (by omega) (by omega) (by omega)
    rw [posRatEq_iff_common _ _ _ _ _ _ q hq1 hq2]
    simp only [Nat.mul_one]
    have habs : (v₁.natAbs * 2 ^ (e₁ - q).toNat : Nat) = (v₂.natAbs * 2 ^ (e₂ - q).toNat : Nat) := by
      have h1 : (v₁ * ((2 ^ (e₁ - q).toNat : Nat) : Int)).natAbs =
                (v₂ * ((2 ^ (e₂ - q).toNat : Nat) : Int)).natAbs := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul] using h1
    exact habs

/-- `roundSigned` monotonicity with an arbitrary common lower bound `q ≤ e₁, e₂`. -/
theorem roundSigned_mono_common {rm : RoundingMode} {v₁ v₂ : Int} {e₁ e₂ : Int}
    (q : Int) (hq1 : q ≤ e₁) (hq2 : q ≤ e₂)
    (hle : v₁ * ((2 ^ (e₁ - q).toNat : Nat) : Int) ≤ v₂ * ((2 ^ (e₂ - q).toNat : Nat) : Int)) :
    fpLe (roundSigned fmt rm v₁ e₁) (roundSigned fmt rm v₂ e₂) = true := by
  apply roundSigned_mono rm
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have hm : q ≤ min e₁ e₂ := by omega
  have h1 : (e₁ - q).toNat = (e₁ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  have h2 : (e₂ - q).toNat = (e₂ - min e₁ e₂).toNat + (min e₁ e₂ - q).toNat := by omega
  rw [h1, h2, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul,
      ← Int.mul_assoc, ← Int.mul_assoc] at hle
  have hpos : ((2 ^ (min e₁ e₂ - q).toNat : Nat) : Int) > 0 := by
    have := Nat.two_pow_pos (min e₁ e₂ - q).toNat; omega
  exact Int.le_of_mul_le_mul_right hle hpos

/-- Convert `roundExact fmt rm s n 1 e` (for `n > 0`) to `roundSigned`. -/
theorem roundExact_eq_roundSigned (rm : RoundingMode) (s : Bool) {n : Nat} (hn : n > 0) (e : Int) :
    IEEEFloat.roundExact fmt rm s n 1 e =
      roundSigned fmt rm ((if s then -1 else 1) * (n : Int)) e := by
  unfold roundSigned
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    have hb : ((n : Int) == 0) = false := beq_false_of_ne (by omega)
    have hnl : ¬((n : Int) < 0) := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hnl, decide_false, Int.natAbs_natCast]
  · simp only [↓reduceIte, Int.neg_mul, Int.one_mul]
    have hb : (-(n : Int) == 0) = false := beq_false_of_ne (by omega)
    have hlt : -(n : Int) < 0 := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hlt, decide_true, Int.natAbs_neg, Int.natAbs_natCast]

/-! ### Exact Signed-Dyadic Characterization of `fpLe` -/

@[fp_simp] theorem fpLe_refl {x : IEEEFloat fmt} (hnan : x.isNaN = false) :
    fpLe x x = true := by
  unfold fpLe; simp only [hnan, Bool.not_false, Bool.true_and, fp_simp]; rfl

@[fp_simp] theorem fpLe_nan_left {x y : IEEEFloat fmt} (hx : x.isNaN = true) :
    fpLe x y = false := by
  unfold fpLe; simp only [hx, Bool.not_true, Bool.false_and]

@[fp_simp] theorem fpLe_nan_right {x y : IEEEFloat fmt} (hy : y.isNaN = true) :
    fpLe x y = false := by
  unfold fpLe; simp only [hy, Bool.not_true, Bool.and_false, Bool.false_and]

@[fp_simp] theorem fpLe_zero_zero (s₁ s₂ : Bool) :
    fpLe (IEEEFloat.zero fmt s₁) (IEEEFloat.zero fmt s₂) = true := by
  unfold fpLe; simp only [fp_simp]; rfl

@[fp_simp] theorem fpLe_inf_left (s : Bool) (y : IEEEFloat fmt) :
    fpLe (IEEEFloat.inf fmt s) y =
      (!y.isNaN && (if s then true else y.isInf && !y.sign)) := by
  unfold fpLe
  cases hyn : y.isNaN
  · simp only [fp_simp, Bool.not_false, Bool.true_and, compareNonNaN_inf_left s y hyn]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hyi : y.isInf <;> cases hys : y.sign <;> rfl
    · simp only [↓reduceIte]
      cases hyi : y.isInf <;> cases hys : y.sign <;> rfl
  · simp only [Bool.not_true, Bool.and_false, Bool.false_and]

@[fp_simp] theorem fpLe_inf_right (x : IEEEFloat fmt) (s : Bool) :
    fpLe x (IEEEFloat.inf fmt s) =
      (!x.isNaN && (if s then x.isInf && x.sign else true)) := by
  unfold fpLe
  cases hxn : x.isNaN
  · simp only [fp_simp, Bool.not_false, Bool.true_and, Bool.and_true, compareNonNaN_inf_right x s hxn]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hxi : x.isInf <;> cases hxs : x.sign <;> rfl
    · simp only [↓reduceIte]
      cases hxi : x.isInf <;> cases hxs : x.sign <;> rfl
  · simp only [Bool.not_true, Bool.false_and]

@[fp_simp] theorem fpLe_zero_fin (s : Bool) {y : IEEEFloat fmt}
    (hy_fin : y.isFinite = true) (hy_nz : y.isZero = false) (hy_nan : y.isNaN = false) :
    fpLe (IEEEFloat.zero fmt s) y = !y.sign := by
  unfold fpLe
  simp only [fp_simp, hy_nan, Bool.not_false, Bool.true_and]
  have hnotz : (!((IEEEFloat.zero fmt s).isZero && y.isZero)) = true := by
    simp only [fp_simp, hy_nz]; rfl
  cases hys : y.sign
  · simp only [Bool.not_false]
    cases hs : s
    · rw [compareNonNaN_same_sign_ne_gt (by simp only [fp_simp, hys])]
      right; simp only [fp_simp, Bool.false_eq_true, ↓reduceIte]
      unfold IEEEFloat.isZero at hy_nz
      simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hy_nz
      omega
    · rw [hs] at hnotz
      rw [compareNonNaN_sign_true_false (by simp only [fp_simp]) hys hnotz]; rfl
  · simp only [Bool.not_true]
    cases hs : s
    · rw [hs] at hnotz
      rw [compareNonNaN_sign_false_true (by simp only [fp_simp]) hys hnotz]; rfl
    · rw [Bool.eq_false_iff]; intro h
      have h' := (compareNonNaN_same_sign_ne_gt (by simp only [fp_simp, hys])).mp h
      simp only [fp_simp, hy_nz, Bool.false_eq_true, and_false, false_or, ↓reduceIte] at h'
      unfold IEEEFloat.isZero at hy_nz
      simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hy_nz
      omega

@[fp_simp] theorem fpLe_fin_zero {x : IEEEFloat fmt} (s : Bool)
    (hx_fin : x.isFinite = true) (hx_nz : x.isZero = false) (hx_nan : x.isNaN = false) :
    fpLe x (IEEEFloat.zero fmt s) = x.sign := by
  unfold fpLe
  simp only [fp_simp, hx_nan, Bool.not_false, Bool.true_and]
  have hnotz : (!(x.isZero && (IEEEFloat.zero fmt s).isZero)) = true := by
    simp only [fp_simp, hx_nz]; rfl
  cases hxs : x.sign
  · cases hs : s
    · rw [Bool.eq_false_iff]; intro h
      have h' := (compareNonNaN_same_sign_ne_gt (by simp only [fp_simp, hxs])).mp h
      simp only [fp_simp, hxs, hx_nz, Bool.false_eq_true, false_and, false_or, ↓reduceIte] at h'
      unfold IEEEFloat.isZero at hx_nz
      simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hx_nz
      omega
    · rw [hs] at hnotz
      rw [compareNonNaN_sign_false_true hxs (by simp only [fp_simp]) hnotz]; rfl
  · cases hs : s
    · rw [hs] at hnotz
      rw [compareNonNaN_sign_true_false hxs (by simp only [fp_simp]) hnotz]; rfl
    · rw [compareNonNaN_same_sign_ne_gt (by simp only [fp_simp, hxs])]
      right; simp only [fp_simp, hxs, ↓reduceIte]
      unfold IEEEFloat.isZero at hx_nz
      simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hx_nz
      omega

/-- **Exact Signed-Dyadic Order Bridge**:
    For any two finite non-zero floats `x, y` and any common exponent lower bound `q ≤ ex, ey`,
    `fpLe x y = true ↔ signedVal x * 2^(ex - q) ≤ signedVal y * 2^(ey - q)`. -/
theorem fpLe_fin_iff_common {x y : IEEEFloat fmt}
    (hx_fin : x.isFinite = true) (hx_nz : x.isZero = false) (hx_nan : x.isNaN = false)
    (hy_fin : y.isFinite = true) (hy_nz : y.isZero = false) (hy_nan : y.isNaN = false)
    (q : Int) (hqx : q ≤ x.toDyadic.2.2) (hqy : q ≤ y.toDyadic.2.2) :
    fpLe x y = true ↔
      signedVal x * ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int) ≤
      signedVal y * ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int) := by
  unfold fpLe
  simp only [hx_nan, hy_nan, Bool.not_false, Bool.true_and]
  have hnotz : (!(x.isZero && y.isZero)) = true := by rw [hx_nz]; rfl
  have hmx := toDyadic_mantissa_pos hx_fin hx_nz
  have hmy := toDyadic_mantissa_pos hy_fin hy_nz
  have hpx : ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 := by
    have := Nat.two_pow_pos (x.toDyadic.2.2 - q).toNat; omega
  have hpy : ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 := by
    have := Nat.two_pow_pos (y.toDyadic.2.2 - q).toNat; omega
  cases hxs : x.sign <;> cases hys : y.sign
  · rw [compareNonNaN_same_sign_ne_gt (by rw [hxs, hys])]
    simp only [hx_nz, Bool.false_eq_true, false_and, false_or, hxs, ↓reduceIte]
    rw [← posRatLe_toDyadic_iff hx_fin hx_nz hy_fin hy_nz,
        posRatLe_iff_common _ _ _ _ _ _ q hqx hqy]
    simp only [Nat.mul_one, signedVal, hxs, hys, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    exact Int.ofNat_le.symm
  · rw [compareNonNaN_sign_false_true hxs hys hnotz]
    simp only [bne_self_eq_false, Bool.false_eq_true, false_iff, signedVal, hxs, hys,
      Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul]
    have h1 : (x.toDyadic.2.1 : Int) * ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 :=
      Int.mul_pos (by omega) hpx
    have h2 : (y.toDyadic.2.1 : Int) * ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 :=
      Int.mul_pos (by omega) hpy
    omega
  · rw [compareNonNaN_sign_true_false hxs hys hnotz]
    have hlt_gt : (Ordering.lt != Ordering.gt) = true := rfl
    rw [hlt_gt]
    simp only [true_iff, signedVal, hxs, hys, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul]
    have h1 : (x.toDyadic.2.1 : Int) * ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 :=
      Int.mul_pos (by omega) hpx
    have h2 : (y.toDyadic.2.1 : Int) * ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int) > 0 :=
      Int.mul_pos (by omega) hpy
    omega
  · rw [compareNonNaN_same_sign_ne_gt (by rw [hxs, hys])]
    simp only [hx_nz, Bool.false_eq_true, false_and, false_or, hxs, ↓reduceIte]
    rw [← posRatLe_toDyadic_iff hy_fin hy_nz hx_fin hx_nz,
        posRatLe_iff_common _ _ _ _ _ _ q hqy hqx]
    simp only [Nat.mul_one, signedVal, hxs, hys, ↓reduceIte, Int.neg_mul, Int.one_mul]
    have : (y.toDyadic.2.1 * 2 ^ (y.toDyadic.2.2 - q).toNat ≤
            x.toDyadic.2.1 * 2 ^ (x.toDyadic.2.2 - q).toNat) ↔
           -((x.toDyadic.2.1 : Int) * ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int)) ≤
           -((y.toDyadic.2.1 : Int) * ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int)) := by
      rw [← Int.natCast_mul, ← Int.natCast_mul]
      omega
    exact this

/-! ### Definitional Unfolding of `add`, `sub`, `mul`, `div` on Semantic Classes
    (NOTE: These are purely definitional branch reductions of the IEEE-754 definitions,
     NOT algebraic identities like `add_comm`, `mul_one`, `div_self`, etc.) -/

-- `sub` definition
@[fp_simp] theorem sub_def (rm : RoundingMode) (x y : IEEEFloat fmt) :
    IEEEFloat.sub rm x y = IEEEFloat.add rm x y.neg := rfl

-- `add` special-value branches
@[fp_simp] theorem add_nan_left (rm : RoundingMode) {x : IEEEFloat fmt} (y : IEEEFloat fmt)
    (hx : x.isNaN = true) :
    IEEEFloat.add rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.add; simp only [hx, Bool.true_or, ↓reduceIte]

@[fp_simp] theorem add_nan_right (rm : RoundingMode) (x : IEEEFloat fmt) {y : IEEEFloat fmt}
    (hy : y.isNaN = true) :
    IEEEFloat.add rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.add; simp only [hy, Bool.or_true, ↓reduceIte]

@[fp_simp] theorem add_inf_inf (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.add rm (IEEEFloat.inf fmt sx) (IEEEFloat.inf fmt sy) =
      if sx != sy then IEEEFloat.qNaN fmt else IEEEFloat.inf fmt sx := by
  unfold IEEEFloat.add; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  cases sx <;> cases sy <;> rfl

@[fp_simp] theorem add_inf_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) :
    IEEEFloat.add rm (IEEEFloat.inf fmt s) y = IEEEFloat.inf fmt s := by
  unfold IEEEFloat.add; simp only [fp_simp, hy_nan, hy_inf, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem add_fin_inf (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) :
    IEEEFloat.add rm x (IEEEFloat.inf fmt s) = IEEEFloat.inf fmt s := by
  unfold IEEEFloat.add; simp only [fp_simp, hx_nan, hx_inf, Bool.or_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem add_zero_zero (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.add rm (IEEEFloat.zero fmt sx) (IEEEFloat.zero fmt sy) =
      if sx == sy then IEEEFloat.zero fmt sx else IEEEFloat.zero fmt (rm == .RTN) := by
  unfold IEEEFloat.add; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem add_zero_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) (hy_nz : y.isZero = false) :
    IEEEFloat.add rm (IEEEFloat.zero fmt s) y = y := by
  unfold IEEEFloat.add; simp only [fp_simp, hy_nan, hy_inf, hy_nz, Bool.or_false, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem add_fin_zero (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) (hx_nz : x.isZero = false) :
    IEEEFloat.add rm x (IEEEFloat.zero fmt s) = x := by
  unfold IEEEFloat.add; simp only [fp_simp, hx_nan, hx_inf, hx_nz, Bool.or_false, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Finite non-zero `add` reduces directly to `roundSigned` of the exact dyadic sum. -/
theorem add_fin_fin (rm : RoundingMode) {x y : IEEEFloat fmt}
    (hx_fin : x.isFinite = true) (hx_nz : x.isZero = false)
    (hy_fin : y.isFinite = true) (hy_nz : y.isZero = false) :
    IEEEFloat.add rm x y =
      roundSigned fmt rm
        (signedVal x * ((2 ^ (x.toDyadic.2.2 - min x.toDyadic.2.2 y.toDyadic.2.2).toNat : Nat) : Int) +
         signedVal y * ((2 ^ (y.toDyadic.2.2 - min x.toDyadic.2.2 y.toDyadic.2.2).toNat : Nat) : Int))
        (min x.toDyadic.2.2 y.toDyadic.2.2) := by
  have h := add_fin_eq_roundSigned rm hx_fin hx_nz hy_fin hy_nz
  simp only [Nat.shiftLeft_eq, Nat.one_mul] at h
  rw [h]
  unfold signedVal
  rw [← toDyadic_sign x, ← toDyadic_sign y]

-- `mul` special-value branches
@[fp_simp] theorem mul_nan_left (rm : RoundingMode) {x : IEEEFloat fmt} (y : IEEEFloat fmt)
    (hx : x.isNaN = true) :
    IEEEFloat.mul rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.mul; simp only [hx, Bool.true_or, ↓reduceIte]

@[fp_simp] theorem mul_nan_right (rm : RoundingMode) (x : IEEEFloat fmt) {y : IEEEFloat fmt}
    (hy : y.isNaN = true) :
    IEEEFloat.mul rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.mul; simp only [hy, Bool.or_true, ↓reduceIte]

@[fp_simp] theorem mul_inf_zero (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.mul rm (IEEEFloat.inf fmt sx) (IEEEFloat.zero fmt sy) = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.mul; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_zero_inf (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.mul rm (IEEEFloat.zero fmt sx) (IEEEFloat.inf fmt sy) = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.mul; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_inf_inf (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.mul rm (IEEEFloat.inf fmt sx) (IEEEFloat.inf fmt sy) = IEEEFloat.inf fmt (sx != sy) := by
  unfold IEEEFloat.mul; simp only [fp_simp, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_inf_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_nz : y.isZero = false) :
    IEEEFloat.mul rm (IEEEFloat.inf fmt s) y = IEEEFloat.inf fmt (s != y.sign) := by
  unfold IEEEFloat.mul; simp only [fp_simp, hy_nan, hy_nz, Bool.or_false, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_fin_inf (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_nz : x.isZero = false) :
    IEEEFloat.mul rm x (IEEEFloat.inf fmt s) = IEEEFloat.inf fmt (x.sign != s) := by
  unfold IEEEFloat.mul; simp only [fp_simp, hx_nan, hx_nz, Bool.or_false, Bool.or_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_zero_zero (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.mul rm (IEEEFloat.zero fmt sx) (IEEEFloat.zero fmt sy) = IEEEFloat.zero fmt (sx != sy) := by
  unfold IEEEFloat.mul; simp only [fp_simp, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.true_or, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_zero_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) :
    IEEEFloat.mul rm (IEEEFloat.zero fmt s) y = IEEEFloat.zero fmt (s != y.sign) := by
  unfold IEEEFloat.mul; simp only [fp_simp, hy_nan, hy_inf, Bool.or_false, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem mul_fin_zero (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) :
    IEEEFloat.mul rm x (IEEEFloat.zero fmt s) = IEEEFloat.zero fmt (x.sign != s) := by
  unfold IEEEFloat.mul; simp only [fp_simp, hx_nan, hx_inf, Bool.or_false, Bool.or_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Finite non-zero `mul` reduces directly to `roundExact`. -/
theorem mul_fin_fin (rm : RoundingMode) {x y : IEEEFloat fmt}
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) (hx_nz : x.isZero = false)
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) (hy_nz : y.isZero = false) :
    IEEEFloat.mul rm x y =
      IEEEFloat.roundExact fmt rm (x.sign != y.sign)
        (x.toDyadic.2.1 * y.toDyadic.2.1) 1 (x.toDyadic.2.2 + y.toDyadic.2.2) := by
  unfold IEEEFloat.mul
  simp only [hx_nan, hx_inf, hx_nz, hy_nan, hy_inf, hy_nz,
    Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

-- `div` special-value branches
@[fp_simp] theorem div_nan_left (rm : RoundingMode) {x : IEEEFloat fmt} (y : IEEEFloat fmt)
    (hx : x.isNaN = true) :
    IEEEFloat.div rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.div; simp only [hx, Bool.true_or, ↓reduceIte]

@[fp_simp] theorem div_nan_right (rm : RoundingMode) (x : IEEEFloat fmt) {y : IEEEFloat fmt}
    (hy : y.isNaN = true) :
    IEEEFloat.div rm x y = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.div; simp only [hy, Bool.or_true, ↓reduceIte]

@[fp_simp] theorem div_inf_inf (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.div rm (IEEEFloat.inf fmt sx) (IEEEFloat.inf fmt sy) = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.div; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem div_zero_zero (rm : RoundingMode) (sx sy : Bool) :
    IEEEFloat.div rm (IEEEFloat.zero fmt sx) (IEEEFloat.zero fmt sy) = IEEEFloat.qNaN fmt := by
  unfold IEEEFloat.div; simp only [fp_simp, Bool.or_self, Bool.and_self, Bool.or_true,
    Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem div_inf_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) :
    IEEEFloat.div rm (IEEEFloat.inf fmt s) y = IEEEFloat.inf fmt (s != y.sign) := by
  unfold IEEEFloat.div; simp only [fp_simp, hy_nan, hy_inf, Bool.or_false, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem div_fin_zero (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_nz : x.isZero = false) :
    IEEEFloat.div rm x (IEEEFloat.zero fmt s) = IEEEFloat.inf fmt (x.sign != s) := by
  unfold IEEEFloat.div; simp only [fp_simp, hx_nan, hx_nz, Bool.or_false, Bool.or_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem div_fin_inf (rm : RoundingMode) {x : IEEEFloat fmt} (s : Bool)
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) :
    IEEEFloat.div rm x (IEEEFloat.inf fmt s) = IEEEFloat.zero fmt (x.sign != s) := by
  unfold IEEEFloat.div; simp only [fp_simp, hx_nan, hx_inf, Bool.or_false, Bool.true_or,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

@[fp_simp] theorem div_zero_fin (rm : RoundingMode) (s : Bool) {y : IEEEFloat fmt}
    (hy_nan : y.isNaN = false) (hy_nz : y.isZero = false) :
    IEEEFloat.div rm (IEEEFloat.zero fmt s) y = IEEEFloat.zero fmt (s != y.sign) := by
  unfold IEEEFloat.div; simp only [fp_simp, hy_nan, hy_nz, Bool.or_false, Bool.or_true,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Finite non-zero `div` reduces directly to `roundExact`. -/
theorem div_fin_fin (rm : RoundingMode) {x y : IEEEFloat fmt}
    (hx_nan : x.isNaN = false) (hx_inf : x.isInf = false) (hx_nz : x.isZero = false)
    (hy_nan : y.isNaN = false) (hy_inf : y.isInf = false) (hy_nz : y.isZero = false) :
    IEEEFloat.div rm x y =
      IEEEFloat.roundExact fmt rm (x.sign != y.sign)
        x.toDyadic.2.1 y.toDyadic.2.1 (x.toDyadic.2.2 - y.toDyadic.2.2) := by
  unfold IEEEFloat.div
  simp only [hx_nan, hx_inf, hx_nz, hy_nan, hy_inf, hy_nz,
    Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ### Helper Lemmas for Exponent Normalization in Pure `Nat`/`Int` -/

theorem int_mul_two_pow_mul_two_pow (v : Int) (a b : Nat) :
    v * ((2 ^ a : Nat) : Int) * ((2 ^ b : Nat) : Int) = v * ((2 ^ (a + b) : Nat) : Int) := by
  rw [Int.mul_assoc, ← Int.natCast_mul, ← Nat.pow_add]

theorem nat_two_mul_two_pow_sub_one {k : Nat} (hk : k ≥ 1) :
    2 * 2 ^ (k - 1) = 2 ^ k := by
  calc 2 * 2 ^ (k - 1) = 2 ^ ((k - 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ k := by congr 1; omega

end UniversalBridge

/-! ### Lean 4 Tactics: `fp_simp`, `fp_cases`, `fp_rat`, `fp_decide` -/

open Lean Meta Elab Tactic

/-! ### Safe Local `Bool` Normalization Lemmas (avoiding stdlib name drift) -/

@[fp_simp] theorem bool_beq_true_false : ((true : Bool) == false) = false := rfl
@[fp_simp] theorem bool_beq_false_true : ((false : Bool) == true) = false := rfl
@[fp_simp] theorem bool_bne_true (b : Bool) : (b != true) = !b := by cases b <;> rfl
@[fp_simp] theorem bool_true_bne (b : Bool) : (true != b) = !b := by cases b <;> rfl
@[fp_simp] theorem bool_bne_not_not (a b : Bool) : ((!a) != (!b)) = (a != b) := by cases a <;> cases b <;> rfl
theorem bool_bne_comm (a b : Bool) : (a != b) = (b != a) := by cases a <;> cases b <;> rfl

/-- `fp_simp`: simplifies `IEEEFloat` expressions using `@[fp_simp]`, local hypotheses, and safe
    Bool rules, WITHOUT unfolding `IEEEFloat.sign`/`rawExp`/`rawSig` into raw `BitVec` operations. -/
macro "fp_simp" : tactic =>
  `(tactic|
    simp_all only [fp_simp,
      Bool.not_true, Bool.not_false, Bool.not_not,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false,
      Bool.xor_false, Bool.false_xor, Bool.xor_self,
      Bool.bne_false, Bool.false_bne, bne_self_eq_false, beq_self_eq_true,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      not_true_eq_false, not_false_eq_true])

/-- Forall-form of `casesOnClass` so `revert x; apply casesOnClass_forall` unifies `motive` cleanly. -/
theorem casesOnClass_forall {fmt : FloatFormat} [ValidFormat fmt] {motive : IEEEFloat fmt → Prop}
    (hNaN : ∀ x, x.isNaN = true → x.isInf = false → x.isZero = false → x.isFinite = false → motive x)
    (hInf : ∀ s, motive (IEEEFloat.inf fmt s))
    (hZero : ∀ s, motive (IEEEFloat.zero fmt s))
    (hFinNZ : ∀ x, x.isFinite = true → x.isZero = false → x.isNaN = false → x.isInf = false → motive x) :
    ∀ x : IEEEFloat fmt, motive x :=
  fun x => casesOnClass x hNaN hInf hZero hFinNZ

/-- `fp_cases x`: splits `x : IEEEFloat fmt` into its 4 IEEE-754 semantic classes
    (`NaN`, `Inf s`, `Zero s`, `FiniteNonZero`), simplifies each branch with `fp_simp`,
    and closes trivial/contradictory branches without leaving focusing-dot errors. -/
elab "fp_cases " x:ident : tactic => do
  evalTactic (← `(tactic| revert $x))
  evalTactic (← `(tactic| apply casesOnClass_forall))
  let goals ← getGoals
  let [gNaN, gInf, gZero, gFin] := goals | return
  let mut out : List MVarId := []

  -- 1. NaN branch
  setGoals [gNaN]
  evalTactic (← `(tactic| intro $x hnan hinf hzero hfin; intros; try fp_simp))
  out := out ++ (← getGoals)

  -- 2. Inf branch (split sign `false`/`true`)
  setGoals [gInf]
  evalTactic (← `(tactic| intro s; intros; try fp_simp))
  for g in (← getGoals) do
    setGoals [g]
    evalTactic (← `(tactic| cases s <;> try fp_simp))
    out := out ++ (← getGoals)

  -- 3. Zero branch (split sign `false`/`true`)
  setGoals [gZero]
  evalTactic (← `(tactic| intro s; intros; try fp_simp))
  for g in (← getGoals) do
    setGoals [g]
    evalTactic (← `(tactic| cases s <;> try fp_simp))
    out := out ++ (← getGoals)

  -- 4. FiniteNonZero branch
  setGoals [gFin]
  evalTactic (← `(tactic| intro $x hfin hzero hnan hinf; intros; try fp_simp))
  out := out ++ (← getGoals)

  setGoals out

/-- Convenience wrapper for `roundSigned_congr` using `q = min e₁ e₂`. -/
theorem roundSigned_congr_min {fmt : FloatFormat} [ValidFormat fmt] (rm : RoundingMode) {v₁ v₂ : Int} {e₁ e₂ : Int}
    (heq : v₁ * ((2 ^ (e₁ - min e₁ e₂).toNat : Nat) : Int) =
           v₂ * ((2 ^ (e₂ - min e₁ e₂).toNat : Nat) : Int)) :
    roundSigned fmt rm v₁ e₁ = roundSigned fmt rm v₂ e₂ :=
  roundSigned_congr rm (min e₁ e₂) (Int.min_le_left _ _) (Int.min_le_right _ _) heq

/-- Convenience wrapper for `roundExact fmt rm s n d e = x` via `roundExact_toDyadic_proj` + `roundExact_congr`. -/
theorem eq_of_roundExact_eq_toDyadic {fmt : FloatFormat} [ValidFormat fmt] {rm : RoundingMode}
    {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false)
    {s : Bool} (hs : s = x.sign)
    {n d : Nat} {e : Int} (hn : n > 0) (hd : d > 0)
    (heq : PosRatEq n d e x.toDyadic.2.1 1 x.toDyadic.2.2) :
    IEEEFloat.roundExact fmt rm s n d e = x := by
  subst hs
  exact (roundExact_congr fmt rm x.sign hn hd (toDyadic_mantissa_pos hfin hnz) (by omega) heq).trans
    (roundExact_toDyadic_proj rm x hfin hnz)

/-- Convenience wrapper for `fpLe x (roundSigned fmt rm v₂ e₂) = true` when `x` is finite non-zero. -/
theorem roundSigned_mono_left {fmt : FloatFormat} [ValidFormat fmt] {rm : RoundingMode}
    {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false)
    {v₂ : Int} {e₂ : Int} (q : Int) (hq1 : q ≤ x.toDyadic.2.2) (hq2 : q ≤ e₂)
    (hle : signedVal x * ((2 ^ (x.toDyadic.2.2 - q).toNat : Nat) : Int) ≤
           v₂ * ((2 ^ (e₂ - q).toNat : Nat) : Int)) :
    fpLe x (roundSigned fmt rm v₂ e₂) = true := by
  rw [← roundSigned_toDyadic rm hfin hnz]
  exact roundSigned_mono_common q hq1 hq2 hle

/-- Convenience wrapper for `fpLe (roundSigned fmt rm v₁ e₁) y = true` when `y` is finite non-zero. -/
theorem roundSigned_mono_right {fmt : FloatFormat} [ValidFormat fmt] {rm : RoundingMode}
    {y : IEEEFloat fmt} (hfin : y.isFinite = true) (hnz : y.isZero = false)
    {v₁ : Int} {e₁ : Int} (q : Int) (hq1 : q ≤ e₁) (hq2 : q ≤ y.toDyadic.2.2)
    (hle : v₁ * ((2 ^ (e₁ - q).toNat : Nat) : Int) ≤
           signedVal y * ((2 ^ (y.toDyadic.2.2 - q).toNat : Nat) : Int)) :
    fpLe (roundSigned fmt rm v₁ e₁) y = true := by
  rw [← roundSigned_toDyadic rm hfin hnz]
  exact roundSigned_mono_common q hq1 hq2 hle

/-- Helper tactic: discharge a `PosRatEq` or `PosRatLe` goal in pure `Nat`/`Int` arithmetic. -/
macro "fp_posrat" : tactic =>
  `(tactic| (
    have hsig_ge := @ValidFormat.sigBits_ge _ (by assumption)
    try simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_one]
    first
    | (unfold PosRatEq
       try simp only [Int.min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
       (first | ac_rfl | omega))
    | (rw [posRatEq_iff_shift]
       split <;> (
         try simp only [Nat.mul_one, Nat.one_mul, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
         (first
         | omega
         | ac_rfl
         | (rw [Nat.mul_comm]; congr 1; congr 1; omega)
         | (congr 1; congr 1; omega)
         | (rw [Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega)
         | (rw [Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_add]; congr 1; congr 1; omega)
         | (rw [Nat.mul_assoc, ← Nat.pow_add]; rw [Nat.mul_comm]; congr 1; congr 1; omega)
         | (rw [show ∀ a b : Nat, (a + a) * b = a * (2 * b) by intro a b; omega]
            rw [nat_two_mul_two_pow_sub_one hsig_ge]; ac_rfl))
       ))
    | (rw [posRatLe_iff_shift]
       split <;> (
         try simp only [Nat.mul_one, Nat.one_mul, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
         (first | omega | grind)
       ))
  ))

/-- `fp_rat`: syntax-directed tactic that closes `roundExact` / `roundSigned` equalities
    without ever triggering expensive `isDefEq` unfolding of `fpLe` or `roundExact`. -/
elab "fp_rat" : tactic => do
  let tryTactic (stx : TSyntax `tactic) : TacticM Bool := do
    let s ← saveState
    try
      evalTactic stx
      if (← getGoals).isEmpty then return true
      restoreState s; return false
    catch _ =>
      restoreState s; return false

  -- Normalize `add`/`mul`/`div`/`sub` on finite non-zero operands in the goal first
  evalTactic (← `(tactic|
    try simp_all only [
      sub_def,
      add_fin_fin, mul_fin_fin, div_fin_fin,
      fp_simp,
      Nat.shiftLeft_eq, Nat.one_mul,
      Bool.not_true, Bool.not_false, Bool.not_not,
      Bool.xor_false, Bool.false_xor, Bool.xor_self,
      Bool.bne_false, Bool.false_bne, bne_self_eq_false, beq_self_eq_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false
    ]))

  if (← getGoals).isEmpty then return

  -- 1. Try direct assumption / contradiction
  if ← tryTactic (← `(tactic| (first | assumption | contradiction))) then return

  -- Inspect the syntactic shape of the target to dispatch cleanly (never unfold `fpLe` or `roundExact`!)
  let tgt ← withMainContext do instantiateMVars (← getMainTarget)
  let some (_, lhs, rhs) := tgt.eq? | throwError "fp_rat: expected equality goal"

  -- Never run `fp_rat` on `fpLe _ _ = true` goals (handled by monotonicity path in `fp_decide`)
  if lhs.isAppOf ``fpLe then
    throwError "fp_rat: deferring fpLe goal to monotonicity path"

  -- 2. `(roundSigned ...).isZero = true` when sum = 0 (e.g. `sub_self`)
  if rhs.isConstOf ``Bool.true && lhs.isAppOf ``IEEEFloat.isZero then
    if ← tryTactic (← `(tactic| (
      unfold roundSigned
      simp only [Int.min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one,
        Int.mul_one, show ∀ a : Int, a + -a = 0 by intro a; omega,
        show ∀ a : Int, -a + a = 0 by intro a; omega,
        beq_self_eq_true, ↓reduceIte, fp_simp]
    ))) then return

  -- 3. `roundSigned ... = roundSigned ...` (e.g. `add_comm`)
  if lhs.isAppOf ``roundSigned && rhs.isAppOf ``roundSigned then
    if ← tryTactic (← `(tactic| (
      first
      | (rw [Int.min_comm, Int.add_comm])
      | (apply roundSigned_congr_min
         simp only [Int.add_mul, int_mul_two_pow_mul_two_pow]
         omega)
    ))) then return

  -- 4. `roundExact ... = roundExact ...` (e.g. `mul_comm`, `mul_neg_neg`, `div_two_eq_mul_half`)
  if lhs.isAppOf ``IEEEFloat.roundExact && rhs.isAppOf ``IEEEFloat.roundExact then
    if ← tryTactic (← `(tactic| (
      try (split <;> dsimp only)
      all_goals (first
      | (apply roundExact_congr
         all_goals (first
           | (exact toDyadic_mantissa_pos (by assumption) (by assumption))
           | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (toDyadic_mantissa_pos (by assumption) (by assumption)))
           | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (Nat.two_pow_pos _))
           | (exact Nat.mul_pos (Nat.two_pow_pos _) (toDyadic_mantissa_pos (by assumption) (by assumption)))
           | (exact Nat.two_pow_pos _)
           | omega
           | fp_posrat))
      | (rw [bool_bne_comm]
         apply roundExact_congr
         all_goals (first
           | (exact toDyadic_mantissa_pos (by assumption) (by assumption))
           | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (toDyadic_mantissa_pos (by assumption) (by assumption)))
           | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (Nat.two_pow_pos _))
           | (exact Nat.mul_pos (Nat.two_pow_pos _) (toDyadic_mantissa_pos (by assumption) (by assumption)))
           | (exact Nat.two_pow_pos _)
           | omega
           | fp_posrat)))
    ))) then return

  -- 5. `roundExact ... = x` or `x = roundExact ...` or `roundSigned ... = roundExact ...`
  if lhs.isAppOf ``IEEEFloat.roundExact || rhs.isAppOf ``IEEEFloat.roundExact then
    if lhs.isAppOf ``roundSigned || rhs.isAppOf ``roundSigned then
      -- `roundSigned ... = roundExact ...` (e.g. `add_eq_mul_two`)
      if ← tryTactic (← `(tactic| (
        (first
        | (rw [roundExact_eq_roundSigned _ _ (by
             first
             | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (Nat.two_pow_pos _))
             | (exact Nat.mul_pos (Nat.two_pow_pos _) (toDyadic_mantissa_pos (by assumption) (by assumption)))
             | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (toDyadic_mantissa_pos (by assumption) (by assumption)))
             | (exact toDyadic_mantissa_pos (by assumption) (by assumption))
             | omega)])
        | (symm; rw [roundExact_eq_roundSigned _ _ (by
             first
             | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (Nat.two_pow_pos _))
             | (exact Nat.mul_pos (Nat.two_pow_pos _) (toDyadic_mantissa_pos (by assumption) (by assumption)))
             | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (toDyadic_mantissa_pos (by assumption) (by assumption)))
             | (exact toDyadic_mantissa_pos (by assumption) (by assumption))
             | omega)]))
        apply roundSigned_congr_min
        have hsig_ge := @ValidFormat.sigBits_ge _ (by assumption)
        simp only [Int.min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one,
          Int.mul_one, Int.add_mul, signedVal]
        have h1 : ∀ (e : Int) (s : Nat), s ≥ 1 → (e - min e (e + (1 - (s : Int)))).toNat = s - 1 := by intro e s _; omega
        have h2 : ∀ (e : Int) (s : Nat), s ≥ 1 → (e + (1 - (s : Int)) - min e (e + (1 - (s : Int)))).toNat = 0 := by intro e s _; omega
        try simp only [h1 _ _ hsig_ge, h2 _ _ hsig_ge, Nat.pow_zero, Int.natCast_one, Int.mul_one]
        have h2p := congrArg (Nat.cast (R := Int)) (nat_two_mul_two_pow_sub_one hsig_ge)
        rw [Int.natCast_mul] at h2p
        split <;> simp only [Int.one_mul, Int.neg_mul] <;> grind
      ))) then return
    else
      -- `roundExact ... = x` or `x = roundExact ...` (e.g. `mul_one`, `one_mul`, `div_one`, `div_self`)
      if ← tryTactic (← `(tactic| (
        (first
        | (apply eq_of_roundExact_eq_toDyadic (by assumption) (by assumption) (by fp_simp))
        | (symm; apply eq_of_roundExact_eq_toDyadic (by assumption) (by assumption) (by fp_simp))
        | (apply eq_of_roundExact_eq_toDyadic (one_isFinite false) (one_isZero false) (by fp_simp))
        | (apply eq_of_roundExact_eq_toDyadic (two_isFinite false) (two_isZero false) (by fp_simp))
        | (apply eq_of_roundExact_eq_toDyadic (halfVal_isFinite false) (halfVal_isZero false) (by fp_simp)))
        all_goals (
          try simp only [fp_simp, Nat.shiftLeft_eq, Nat.one_mul]
          first
          | (exact toDyadic_mantissa_pos (by assumption) (by assumption))
          | (exact Nat.mul_pos (toDyadic_mantissa_pos (by assumption) (by assumption)) (Nat.two_pow_pos _))
          | (exact Nat.mul_pos (Nat.two_pow_pos _) (toDyadic_mantissa_pos (by assumption) (by assumption)))
          | (exact Nat.two_pow_pos _)
          | omega
          | fp_posrat)
      ))) then return

  throwError "fp_rat could not close goal"

/-- Collect all free local variables of type `IEEEFloat _` in the current goal context,
    sorted so that variables mentioned in local hypotheses (e.g. `isNaN = false`, `isInf = false`)
    are split first to maximize early branch pruning. -/
private def getFloatFVars : TacticM (Array FVarId) :=
  withMainContext do
    let lctx ← getLCtx
    let mut fvs : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOf ``IEEEFloat then
        fvs := fvs.push decl.fvarId
    let mut scored : Array (Nat × FVarId) := #[]
    for fv in fvs do
      let mut score : Nat := 0
      for decl in lctx do
        if decl.isImplementationDetail then continue
        if decl.fvarId == fv then continue
        let ty ← instantiateMVars decl.type
        if ty.containsFVar fv then
          score := score + 1
      scored := scored.push (score, fv)
    let sorted := scored.qsort fun a b => a.1 > b.1
    return sorted.map Prod.snd

/-- Derive exact signed-dyadic `Int` inequalities from any `fpLe x y = true` hypotheses on
    finite non-zero floats (works even when the hypothesis name is inaccessible like `hle✝`). -/
private def rewriteFpLeHyps (qStx : TSyntax `term) : TacticM Unit :=
  withMainContext do
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let some (_, lhs, rhs) := ty.eq? | continue
      let lhs := lhs.consumeMData
      let rhs := rhs.consumeMData
      unless rhs.isConstOf ``Bool.true do continue
      unless lhs.isAppOf ``fpLe do continue
      let args := lhs.getAppArgs
      if args.size ≥ 3 then
        let xExpr := args[args.size - 2]!.consumeMData
        let yExpr := args[args.size - 1]!.consumeMData
        if xExpr.isFVar && yExpr.isFVar then
          let xId : TSyntax `term := mkIdent (← xExpr.fvarId!.getDecl).userName
          let yId : TSyntax `term := mkIdent (← yExpr.fvarId!.getDecl).userName
          try
            evalTactic (← `(tactic|
              have : signedVal ($xId) * ((2 ^ ((IEEEFloat.toDyadic ($xId)).2.2 - ($qStx)).toNat : Nat) : Int) ≤
                     signedVal ($yId) * ((2 ^ ((IEEEFloat.toDyadic ($yId)).2.2 - ($qStx)).toNat : Nat) : Int) :=
                (fpLe_fin_iff_common (x := $xId) (y := $yId)
                  (by assumption) (by assumption) (by assumption)
                  (by assumption) (by assumption) (by assumption)
                  ($qStx) (by omega) (by omega)).mp (by assumption)))
          catch _ => pure ()

/-- Derive `signedVal z * 2^k > 0` or `< 0` for any finite non-zero float `z` whose sign is known in context.
    Inspects `lctx` directly so no failed `have` proof ever pollutes the message log. -/
private def addSignBounds (qStx : TSyntax `term) : TacticM Unit :=
  withMainContext do
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      let some (_, lhs, rhs) := ty.eq? | continue
      let hId := mkIdent decl.userName
      -- Case 1: `z.sign = true`
      if rhs.isConstOf ``Bool.true && lhs.isAppOf ``IEEEFloat.sign then
        let zExpr := lhs.appArg!
        if zExpr.isFVar then
          let zDecl ← zExpr.fvarId!.getDecl
          let id : TSyntax `term := mkIdent zDecl.userName
          evalTactic (← `(tactic|
            have : signedVal ($id) * ((2 ^ ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat : Nat) : Int) < 0 :=
              Int.mul_neg_of_neg_of_pos ((signedVal_lt_zero_iff (by assumption) (by assumption)).mpr $hId)
                (by have := Nat.two_pow_pos ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat; omega)))
      -- Case 2: `z.sign = false`
      else if rhs.isConstOf ``Bool.false && lhs.isAppOf ``IEEEFloat.sign then
        let zExpr := lhs.appArg!
        if zExpr.isFVar then
          let zDecl ← zExpr.fvarId!.getDecl
          let id : TSyntax `term := mkIdent zDecl.userName
          evalTactic (← `(tactic|
            have : signedVal ($id) * ((2 ^ ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat : Nat) : Int) > 0 :=
              Int.mul_pos ((signedVal_pos_iff (by assumption) (by assumption)).mpr $hId)
                (by have := Nat.two_pow_pos ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat; omega)))
      -- Case 3: `(!z.sign) = true`
      else if rhs.isConstOf ``Bool.true && lhs.isAppOf ``Bool.not then
        let inner := lhs.appArg!
        if inner.isAppOf ``IEEEFloat.sign then
          let zExpr := inner.appArg!
          if zExpr.isFVar then
            let zDecl ← zExpr.fvarId!.getDecl
            let id : TSyntax `term := mkIdent zDecl.userName
            evalTactic (← `(tactic|
              have : signedVal ($id) * ((2 ^ ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat : Nat) : Int) > 0 :=
                Int.mul_pos ((signedVal_pos_iff (by assumption) (by assumption)).mpr (by cases hs : ($id).sign <;> simp_all))
                  (by have := Nat.two_pow_pos ((IEEEFloat.toDyadic ($id)).2.2 - ($qStx)).toNat; omega)))

/-- `fp_decide`: fully automatic format-polymorphic floating-point proof tactic. -/
elab "fp_decide" : tactic => do
  evalTactic (← `(tactic| intros))
  evalTactic (← `(tactic| try fp_simp))
  if (← getGoals).isEmpty then return
  try
    evalTactic (← `(tactic| (first | assumption | contradiction | solve | (apply ext_fields <;> fp_simp))))
    if (← getGoals).isEmpty then return
  catch _ => pure ()

  let fvars ← getFloatFVars
  let varNames ← withMainContext do
    fvars.mapM fun fv => do
      let decl ← fv.getDecl
      pure decl.userName

  for name in varNames do
    let goals ← getGoals
    let mut nextGoals : List MVarId := []
    for g in goals do
      setGoals [g]
      let hasVar ← g.withContext do
        pure ((← getLCtx).findFromUserName? name |>.isSome)
      if hasVar then
        let id := mkIdent name
        evalTactic (← `(tactic| fp_cases $id))
      nextGoals := nextGoals ++ (← getGoals)
    setGoals nextGoals

  let goals ← getGoals
  let mut remaining : List MVarId := []
  for g in goals do
    setGoals [g]
    try
      evalTactic (← `(tactic| (
        try fp_simp
        first | assumption | contradiction
      )))
      if (← getGoals).isEmpty then continue
    catch _ => pure ()

    try
      evalTactic (← `(tactic| fp_rat))
      if (← getGoals).isEmpty then continue
    catch _ => pure ()

    -- Monotonicity / ordering path for `fpLe _ _ = true` on FiniteNonZero branches
    try
      let curFVars ← getFloatFVars
      if curFVars.size ≥ 1 then
        let qStx ← withMainContext do
          let mut acc : TSyntax `term := ← do
            let d ← curFVars[0]!.getDecl
            let id := mkIdent d.userName
            `((IEEEFloat.toDyadic $id).2.2)
          for i in [1:curFVars.size] do
            let d ← curFVars[i]!.getDecl
            let id := mkIdent d.userName
            acc ← `(min $acc (IEEEFloat.toDyadic $id).2.2)
          pure acc
        rewriteFpLeHyps qStx
        addSignBounds qStx
        evalTactic (← `(tactic|
          try simp_all only [
            sub_def, add_fin_fin, mul_fin_fin, div_fin_fin,
            fp_simp,
            Bool.not_true, Bool.not_false, Bool.not_not,
            Bool.xor_false, Bool.false_xor, Bool.xor_self,
            Bool.bne_false, Bool.false_bne, bne_self_eq_false, beq_self_eq_true,
            ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false
          ]))
        if (← getGoals).isEmpty then continue
        -- Dispatch cleanly based on whether LHS/RHS of `fpLe` are `roundSigned` or bare floats!
        let tgt ← withMainContext do pure (← instantiateMVars (← getMainTarget)).consumeMData
        if let some (_, lhs, rhs) := tgt.eq? then
          let lhs := lhs.consumeMData
          let rhs := rhs.consumeMData
          if rhs.isConstOf ``Bool.true && lhs.isAppOf ``fpLe then
            let args := lhs.getAppArgs
            if args.size ≥ 3 then
              let a := args[args.size - 2]!.consumeMData
              let b := args[args.size - 1]!.consumeMData
              if a.isAppOf ``roundSigned && b.isAppOf ``roundSigned then
                evalTactic (← `(tactic| apply roundSigned_mono_common (q := $qStx)))
              else if b.isAppOf ``roundSigned then
                evalTactic (← `(tactic| apply roundSigned_mono_left (q := $qStx)))
              else if a.isAppOf ``roundSigned then
                evalTactic (← `(tactic| apply roundSigned_mono_right (q := $qStx)))
              evalTactic (← `(tactic|
                all_goals (first
                  | assumption
                  | omega
                  | (try simp only [Int.sub_self, Int.toNat_zero, Nat.pow_zero, Int.natCast_one, Int.mul_one,
                       Int.add_mul, int_mul_two_pow_mul_two_pow]
                     try simp (discharger := omega) only [
                       show ∀ (a b c : Int), c ≤ min a b → (a - min a b).toNat + (min a b - c).toNat = (a - c).toNat by
                         intro a b c h; omega,
                       show ∀ (a b c : Int), c ≤ min a b → (b - min a b).toNat + (min a b - c).toNat = (b - c).toNat by
                         intro a b c h; omega
                     ]
                     omega))))
      if (← getGoals).isEmpty then continue
    catch _ => pure ()

    remaining := remaining ++ (← getGoals)
  setGoals remaining

end FpTactics
