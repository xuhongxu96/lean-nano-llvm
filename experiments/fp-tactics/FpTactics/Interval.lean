import FpTactics.Tactic

/-!
# General, Format-Polymorphic Rigorous Interval Arithmetic & `fp_interval` Tactic

Provides a **100% format-polymorphic**, **100% kernel-checked** (zero `bv_decide`, zero
`native_decide`, zero `skipKernelTC`) numerical bound automation engine for ANY `[ValidFormat fmt]`:

1. **Symbolic-Scale Dyadic Intervals (`SInterval`)**:
   Represents a family of positive intervals `[lo, hi] * 2^(k * s - (sigBits + 1))`
   uniformly for all exponent shifts `s ∈ [sMin, sMax]`.
   - When `sMin = sMax = 0`, this is ordinary concrete fixed-point interval arithmetic.
   - For scale-invariant algorithms (e.g. fast inverse square root, Newton-Raphson steps),
     `k` tracks the exponent scaling symbolically so `k * s` cancels automatically across
     multiplications and bit-shift hacks, collapsing all `2^expBits - 2` exponents into 2 parities!
2. **Universal Format-Polymorphic Rounding Error Bound (`roundExact_scaled_interval`)**:
   Proved once over `[ValidFormat fmt]` using `roundExact_mono_pos` and `posRatLe_toDyadic_iff`,
   valid for ALL rounding modes and BOTH normal and subnormal outputs.
3. **Reflected Expression Language (`FPExpr fmt`) & Sound Evaluators**:
   Supports `var`, `const`, `abs`, `add`, `sub`, `mul`, and bit-monotone `bitSubShift`
   (`⟨BitVec.ofNat _ c - (e.bits >>> 1)⟩`), with machine-checked soundness (`evalScaled_sound`).
4. **`fp_interval` Tactic**:
   Automatically reflects any `IEEEFloat fmt` expression in a bound goal
   `fpLe lo expr = true ∧ fpLe expr hi = true` into `FPExpr fmt`, selects exact point-domain
   verification (for small minifloats with `totalBits ≤ 10`) or symbolic-scale interval bisection
   (for larger formats like FP16/BF16/FP32/FP64), and discharges the check in Lean's kernel via `decide`.
-/

namespace FpTactics.Interval

open LeanNanoLlvm
open FpTactics
open ValidFormat

/-! ### 1. Structural Binary-Tree Checker (O(log N) Kernel Depth) -/

/-- Structural binary-tree checker over `[lo, lo + 2^k)`. Reduces cleanly in Lean's kernel
    with recursion depth `k`. -/
def checkPow2 (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => f lo
  | k + 1 => checkPow2 f lo k && checkPow2 f (lo + 2 ^ k) k

theorem checkPow2_sound (f : Nat → Bool) :
    ∀ (k lo : Nat), checkPow2 f lo k = true → ∀ n, lo ≤ n → n < lo + 2 ^ k → f n = true
  | 0, lo, h, n, hlo, hhi => by
    have : n = lo := by omega
    subst this; exact h
  | k + 1, lo, h, n, hlo, hhi => by
    unfold checkPow2 at h
    have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases hlt : n < lo + 2 ^ k
    · exact checkPow2_sound f k lo h1 n hlo hlt
    · have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      exact checkPow2_sound f k (lo + 2 ^ k) h2 n (by omega) (by omega)

/-! ### 2. Format-Polymorphic Symbolic-Scale Intervals (`SInterval`) -/

/-- A symbolic-scale positive fixed-point interval `[lo, hi] * 2^(k * s - (sigBits + 1))`. -/
structure SInterval where
  lo : Nat
  hi : Nat
  k  : Int
  deriving Repr, DecidableEq

/-- `InScaled s z I` asserts that `z : IEEEFloat fmt` is finite, positive, non-zero,
    and its exact dyadic value lies in `[I.lo, I.hi] * 2^(I.k * s - (sigBits + 1))`. -/
def InScaled {fmt : FloatFormat} (s : Int) (z : IEEEFloat fmt) (I : SInterval) : Prop :=
  let eBase : Int := I.k * s - ((fmt.sigBits + 1 : Nat) : Int)
  z.isFinite = true ∧ z.sign = false ∧ z.isZero = false ∧
  PosRatLe I.lo 1 eBase z.toDyadic.2.1 1 z.toDyadic.2.2 ∧
  PosRatLe z.toDyadic.2.1 1 z.toDyadic.2.2 I.hi 1 eBase

/-- Conservative ULP margin (in units of `2^eBase`) valid for all `eBase ≥ eMinBase`
    and all values `< 2^(sigBits + 3) * 2^eBase` (covering both normal and subnormal rounding!). -/
def ulpMargin (fmt : FloatFormat) (eMinBase : Int) : Nat :=
  let subExp : Int := fmt.eMin - (fmt.sigBits : Int)
  let subUlp : Nat := if eMinBase < subExp then 1 <<< (subExp - eMinBase).toNat else 1
  max 4 subUlp

/-- Minimum/maximum of `k * s` for `s ∈ [sMin, sMax]`. -/
def linMin (k sMin sMax : Int) : Int := min (k * sMin) (k * sMax)
def linMax (k sMin sMax : Int) : Int := max (k * sMin) (k * sMax)

theorem linMin_le {k s sMin sMax : Int} (hlo : sMin ≤ s) (hhi : s ≤ sMax) :
    linMin k sMin sMax ≤ k * s := by
  unfold linMin
  by_cases hk : k ≥ 0
  · have : k * sMin ≤ k * s := Int.mul_le_mul_of_nonneg_left hlo hk
    omega
  · have : k * sMax ≤ k * s := Int.mul_le_mul_of_nonpos_left (by omega) hhi
    omega

theorem le_linMax {k s sMin sMax : Int} (hlo : sMin ≤ s) (hhi : s ≤ sMax) :
    k * s ≤ linMax k sMin sMax := by
  unfold linMax
  by_cases hk : k ≥ 0
  · have : k * s ≤ k * sMax := Int.mul_le_mul_of_nonneg_left hhi hk
    omega
  · have : k * s ≤ k * sMin := Int.mul_le_mul_of_nonpos_left (by omega) hlo
    omega

/-! ### 3. Universal Format-Polymorphic Rounding Error Bound -/

section FormatPolymorphicSoundness

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

private theorem posRatLe_trans {a₁ b₁ a₂ b₂ a₃ b₃ : Nat} {e₁ e₂ e₃ : Int}
    (hb₁ : b₁ > 0) (hb₂ : b₂ > 0) (hb₃ : b₃ > 0)
    (hp1 : PosRatLe a₁ b₁ e₁ a₂ b₂ e₂) (hp2 : PosRatLe a₂ b₂ e₂ a₃ b₃ e₃) :
    PosRatLe a₁ b₁ e₁ a₃ b₃ e₃ := by
  let q := min (min e₁ e₂) e₃
  rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)] at hp1 hp2 ⊢
  have hmul : a₁ * b₃ * 2 ^ (e₁ - q).toNat * b₂ * 2 ^ (e₂ - q).toNat ≤
      a₃ * b₁ * 2 ^ (e₃ - q).toNat * b₂ * 2 ^ (e₂ - q).toNat := by
    calc a₁ * b₃ * 2 ^ (e₁ - q).toNat * b₂ * 2 ^ (e₂ - q).toNat
        = (a₁ * b₂ * 2 ^ (e₁ - q).toNat) * (b₃ * 2 ^ (e₂ - q).toNat) := by ac_rfl
      _ ≤ (a₂ * b₁ * 2 ^ (e₂ - q).toNat) * (b₃ * 2 ^ (e₂ - q).toNat) := Nat.mul_le_mul_right _ hp1
      _ = (a₂ * b₃ * 2 ^ (e₂ - q).toNat) * (b₁ * 2 ^ (e₂ - q).toNat) := by ac_rfl
      _ ≤ (a₃ * b₂ * 2 ^ (e₃ - q).toNat) * (b₁ * 2 ^ (e₂ - q).toNat) := Nat.mul_le_mul_right _ hp2
      _ = a₃ * b₁ * 2 ^ (e₃ - q).toNat * b₂ * 2 ^ (e₂ - q).toNat := by ac_rfl
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos _)) hb₂

/-- Universal format-polymorphic rounding error bound for `roundExact fmt rm false a 1 eBase`:
    valid for ANY `[ValidFormat fmt]`, ANY `rm`, and BOTH normal and subnormal outputs. -/
theorem roundExact_dyadic_err (rm : RoundingMode) {a ulp : Nat} {eBase : Int}
    (hulp4 : 4 ≤ ulp)
    (hulp_sub : eBase < fmt.eMin - (fmt.sigBits : Int) → 2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ ulp)
    (ha_lo : ulp ≤ a)
    (hovf : (a < 2 ^ (fmt.sigBits + 1) ∧ eBase + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
            (a < 2 ^ (fmt.sigBits + 3) ∧ eBase + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)) :
    let z := IEEEFloat.roundExact fmt rm false a 1 eBase
    z.isFinite = true ∧ z.sign = false ∧ z.isZero = false ∧
    PosRatLe (a - ulp) 1 eBase z.toDyadic.2.1 1 z.toDyadic.2.2 ∧
    PosRatLe z.toDyadic.2.1 1 z.toDyadic.2.2 (a + ulp) 1 eBase := by
  have ha_pos : a > 0 := by omega
  have hlog_bound : (a.log2 ≤ fmt.sigBits ∧ (a.log2 : Int) + eBase ≤ fmt.eMax) ∨
      (a.log2 < fmt.sigBits + 3 ∧ (a.log2 : Int) + eBase + 1 ≤ fmt.eMax) := by
    have ⟨hlo, _⟩ := nat_log2_bounds ha_pos
    rcases hovf with ⟨hlt1, he1⟩ | ⟨hlt3, he3⟩
    · have hll : a.log2 < fmt.sigBits + 1 := by
        by_cases h : a.log2 < fmt.sigBits + 1
        · exact h
        · have : 2 ^ (fmt.sigBits + 1) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      exact Or.inl ⟨by omega, by omega⟩
    · have hll : a.log2 < fmt.sigBits + 3 := by
        by_cases h : a.log2 < fmt.sigBits + 3
        · exact h
        · have : 2 ^ (fmt.sigBits + 3) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      exact Or.inr ⟨hll, by omega⟩
  have hfl := floorLog2Rat_den_one ha_pos
  have he1_le : (a.log2 : Int) + eBase ≤ fmt.eMax := by
    rcases hlog_bound with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have he1_ge : (a.log2 : Int) + eBase ≥ fmt.eMin - (fmt.sigBits : Int) := by
    by_cases hsub_e : eBase < fmt.eMin - (fmt.sigBits : Int)
    · have hpow_le : 2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ a := Nat.le_trans (hulp_sub hsub_e) ha_lo
      have ⟨_, hhi⟩ := nat_log2_bounds ha_pos
      have : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ a.log2 := by
        by_cases h : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ a.log2
        · exact h
        · have : 2 ^ (a.log2 + 1) ≤ 2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
      omega
    · omega
  have hpack_val : ∀ (re rs : Nat), re < fmt.expMask → rs < 2 ^ fmt.sigBits → (re > 0 ∨ rs > 0) →
      let z := IEEEFloat.pack fmt false re rs
      z.isFinite = true ∧ z.sign = false ∧ z.isZero = false ∧
      z.toDyadic.2.1 = (if re = 0 then rs else 2 ^ fmt.sigBits + rs) ∧
      z.toDyadic.2.2 = (if re = 0 then fmt.eMin - (fmt.sigBits : Int) else (re : Int) - (fmt.bias : Int) - (fmt.sigBits : Int)) := by
    intro re rs hre hrs hnz
    have hre2 : re < 2 ^ fmt.expBits := by rw [expMask_eq] at hre; omega
    have hsign : (IEEEFloat.pack fmt false re rs).sign = false := pack_sign false re rs
    have hre_eq : (IEEEFloat.pack fmt false re rs).rawExp = re := pack_rawExp_of_lt false hre2 rs
    have hrs_eq : (IEEEFloat.pack fmt false re rs).rawSig = rs := pack_rawSig_of_lt false re hrs
    have hfin : (IEEEFloat.pack fmt false re rs).isFinite = true := by
      unfold IEEEFloat.isFinite; simp only [fp_simp, hre_eq, Bool.not_false, Bool.and_true, bne_iff_ne]; omega
    have hzero : (IEEEFloat.pack fmt false re rs).isZero = false := by
      unfold IEEEFloat.isZero; simp only [fp_simp, hre_eq, hrs_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      omega
    refine ⟨hfin, hsign, hzero, ?_, ?_⟩
    · unfold IEEEFloat.toDyadic; simp only [effExp_eq, hre_eq, hrs_eq]
      by_cases h0 : re = 0
      · subst h0; simp
      · have hb : (re == 0) = false := beq_false_of_ne h0
        simp only [hb, h0, Bool.false_eq_true, ↓reduceIte]
        have hor := nat_shiftLeft_or_eq_add (b := 1) hrs
        simpa [Nat.one_mul] using hor
    · unfold IEEEFloat.toDyadic; simp only [effExp_eq, hre_eq, hrs_eq]
      by_cases h0 : re = 0
      · subst h0; simp
      · have hb : (re == 0) = false := beq_false_of_ne h0
        simp only [hb, h0, Bool.false_eq_true, ↓reduceIte]
  have hdiv_bounds : ∀ (k : Nat), 2 ^ k ≤ ulp →
      let q' := a / 2 ^ k
      let q'' := if IEEEFloat.shouldRoundUp rm false q' (a % 2 ^ k) (2 ^ k) then q' + 1 else q'
      (a - ulp) ≤ q'' * 2 ^ k ∧ q'' * 2 ^ k ≤ a + ulp := by
    intro k hk
    dsimp only
    have hdm := Nat.div_add_mod a (2 ^ k)
    have hmod := Nat.mod_lt a (Nat.two_pow_pos k)
    rw [Nat.mul_comm (2 ^ k) (a / 2 ^ k)] at hdm
    split
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · omega
  unfold IEEEFloat.roundExact
  have hnz : (a == 0 || (1 : Nat) == 0) = false := by rw [beq_false_of_ne (by omega)]; rfl
  simp only [hnz, Bool.false_eq_true, ↓reduceIte, hfl]
  have hno_ovf : ¬((a.log2 : Int) + eBase > fmt.eMax + 1) := by omega
  have hno_unf : ¬((a.log2 : Int) + eBase < fmt.eMin - (fmt.sigBits : Int) - 2) := by omega
  simp only [hno_ovf, hno_unf, ↓reduceIte]
  by_cases hsub : (a.log2 : Int) + eBase < fmt.eMin
  · simp only [hsub, ↓reduceIte]
    by_cases hsh : eBase - (fmt.eMin - (fmt.sigBits : Int)) ≥ 0
    · simp only [hsh, ↓reduceIte, Nat.div_one, Nat.mod_one, IEEEFloat.shouldRoundUp,
        beq_self_eq_true, Bool.false_eq_true, Nat.shiftLeft_eq, Nat.one_mul]
      have hq_pos : a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat > 0 :=
        Nat.mul_pos ha_pos (Nat.two_pow_pos _)
      have hq_ne0 : (a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat == 0) = false :=
        beq_false_of_ne (by omega)
      simp only [hq_ne0, Bool.false_eq_true, ↓reduceIte]
      have hlt_s : a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat < 2 ^ fmt.sigBits := by
        have ⟨_, hhi⟩ := nat_log2_bounds ha_pos
        have : a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat <
            2 ^ (a.log2 + 1) * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
        rw [← Nat.pow_add] at this
        have hexp : a.log2 + 1 + (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat ≤ fmt.sigBits := by omega
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) hexp)
      have hnot_c : ¬(a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat ≥ 2 ^ fmt.sigBits) := by omega
      simp only [hnot_c, ↓reduceIte]
      have ⟨hf, hs, hz, hm, he⟩ := hpack_val 0 (a * 2 ^ (eBase - (fmt.eMin - (fmt.sigBits : Int))).toNat)
        (by have := expMask_pos (fmt := fmt); omega) hlt_s (Or.inr hq_pos)
      simp only [↓reduceIte] at hm he
      refine ⟨hf, hs, hz, ?_, ?_⟩
      · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ (fmt.eMin - (fmt.sigBits : Int)) (by omega) (Int.le_refl _)]
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ (fmt.eMin - (fmt.sigBits : Int)) (Int.le_refl _) (by omega)]
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
        exact Nat.mul_le_mul_right _ (by omega)
    · simp only [hsh, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      have hk_pow : 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat ≤ ulp := by
        have : (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat = (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat := by omega
        rw [this]; exact hulp_sub (by omega)
      have ⟨hlo_b, hhi_b⟩ := hdiv_bounds (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat hk_pow
      generalize hq_def : (if IEEEFloat.shouldRoundUp rm false
        (a / 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat)
        (a % 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat)
        (2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat) = true
        then a / 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat + 1
        else a / 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat) = q' at hlo_b hhi_b ⊢
      have hq_pos : q' > 0 := by
        have h1 : a / 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat ≥ 1 :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
        rw [← hq_def]; split <;> omega
      have hq_ne0 : (q' == 0) = false := beq_false_of_ne (by omega)
      simp only [hq_ne0, Bool.false_eq_true, ↓reduceIte]
      have hq_le_s : q' ≤ 2 ^ fmt.sigBits := by
        have hmul : a / 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat < 2 ^ fmt.sigBits := by
          have ⟨_, hhi⟩ := nat_log2_bounds ha_pos
          have : a < 2 ^ fmt.sigBits * 2 ^ (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by
            rw [← Nat.pow_add]
            have hexp : a.log2 + 1 ≤ fmt.sigBits + (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by omega
            exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by omega) hexp)
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr this
        rw [← hq_def]; split <;> omega
      have hmask_ge : fmt.expMask ≥ 3 := by
        rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega
      by_cases hcarry : q' ≥ 2 ^ fmt.sigBits
      · have hq_eq : q' = 2 ^ fmt.sigBits := by omega
        simp only [hcarry, ↓reduceIte]
        have ⟨hf, hs, hz, hm, he⟩ := hpack_val 1 0 (by omega) (Nat.two_pow_pos _) (Or.inl (by omega))
        simp only [show ¬(1 = 0) by omega, ↓reduceIte, Nat.add_zero] at hm he
        have he_eq : ((1 : Nat) : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) = fmt.eMin - (fmt.sigBits : Int) := by
          unfold FloatFormat.eMin; omega
        rw [he_eq] at he
        refine ⟨hf, hs, hz, ?_, ?_⟩
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (Int.le_refl _) (by omega)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          have hexp : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat = (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by omega
          rw [hexp, ← hq_eq]; exact hlo_b
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (by omega) (Int.le_refl _)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          have hexp : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat = (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by omega
          rw [hexp, ← hq_eq]; exact hhi_b
      · simp only [hcarry, ↓reduceIte]
        have ⟨hf, hs, hz, hm, he⟩ := hpack_val 0 q' (by omega) (by omega) (Or.inr hq_pos)
        simp only [↓reduceIte] at hm he
        refine ⟨hf, hs, hz, ?_, ?_⟩
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (Int.le_refl _) (by omega)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          have hexp : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat = (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by omega
          rw [hexp]; exact hlo_b
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (by omega) (Int.le_refl _)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          have hexp : (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat = (-(eBase - (fmt.eMin - (fmt.sigBits : Int)))).toNat := by omega
          rw [hexp]; exact hhi_b
  · simp only [hsub, ↓reduceIte]
    have hshift_eq : eBase - ((a.log2 : Int) + eBase - (fmt.sigBits : Int)) = (fmt.sigBits : Int) - (a.log2 : Int) := by omega
    rw [hshift_eq]
    have he_ge : (a.log2 : Int) + eBase ≥ fmt.eMin := by omega
    have hmask_eq := expMask_eq_two_bias_add_one (fmt := fmt)
    by_cases hsh : (fmt.sigBits : Int) - (a.log2 : Int) ≥ 0
    · simp only [hsh, ↓reduceIte, Nat.div_one, Nat.mod_one, IEEEFloat.shouldRoundUp,
        beq_self_eq_true, Bool.false_eq_true, Nat.shiftLeft_eq, Nat.one_mul]
      have ⟨hlo_l, hhi_l⟩ := nat_log2_bounds ha_pos
      have hq_lo : 2 ^ fmt.sigBits ≤ a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat := by
        have : 2 ^ a.log2 * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat ≤
            a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat := Nat.mul_le_mul_right _ hlo_l
        rw [← Nat.pow_add, show a.log2 + ((fmt.sigBits : Int) - (a.log2 : Int)).toNat = fmt.sigBits by omega] at this
        exact this
      have hq_hi : a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat < 2 ^ (fmt.sigBits + 1) := by
        have : a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat <
            2 ^ (a.log2 + 1) * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat :=
          Nat.mul_lt_mul_of_pos_right hhi_l (Nat.two_pow_pos _)
        rw [← Nat.pow_add, show a.log2 + 1 + ((fmt.sigBits : Int) - (a.log2 : Int)).toNat = fmt.sigBits + 1 by omega] at this
        exact this
      have hnot_c : ¬(a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat ≥ 2 ^ fmt.precision) := by
        simp only [FloatFormat.precision]; omega
      have hnot_ovf : ¬((a.log2 : Int) + eBase > fmt.eMax) := by omega
      simp only [hnot_c, hnot_ovf, ↓reduceIte]
      have hre_lt : ((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat < fmt.expMask := by
        simp only [FloatFormat.eMax] at he1_le; omega
      have hre_pos : ((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat > 0 := by
        simp only [FloatFormat.eMin] at he_ge; omega
      have hrs_lt : a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat - 2 ^ fmt.sigBits < 2 ^ fmt.sigBits := by
        rw [Nat.pow_succ] at hq_hi; omega
      have ⟨hf, hs, hz, hm, he⟩ := hpack_val _ _ hre_lt hrs_lt (Or.inl hre_pos)
      have hre_ne0 : ¬(((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat = 0) := by omega
      simp only [hre_ne0, ↓reduceIte] at hm he
      have hm_eq : 2 ^ fmt.sigBits + (a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat - 2 ^ fmt.sigBits) =
          a * 2 ^ ((fmt.sigBits : Int) - (a.log2 : Int)).toNat := by omega
      have he_eq : (((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) =
          (a.log2 : Int) + eBase - (fmt.sigBits : Int) := by omega
      rw [hm_eq] at hm; rw [he_eq] at he
      refine ⟨hf, hs, hz, ?_, ?_⟩
      · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ ((a.log2 : Int) + eBase - (fmt.sigBits : Int)) (by omega) (Int.le_refl _)]
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
        have hexp : (eBase - ((a.log2 : Int) + eBase - (fmt.sigBits : Int))).toNat = ((fmt.sigBits : Int) - (a.log2 : Int)).toNat := by omega
        rw [hexp]; exact Nat.mul_le_mul_right _ (by omega)
      · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ ((a.log2 : Int) + eBase - (fmt.sigBits : Int)) (Int.le_refl _) (by omega)]
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
        have hexp : (eBase - ((a.log2 : Int) + eBase - (fmt.sigBits : Int))).toNat = ((fmt.sigBits : Int) - (a.log2 : Int)).toNat := by omega
        rw [hexp]; exact Nat.mul_le_mul_right _ (by omega)
    · -- Shift right (`a.log2 > sigBits`), so the right disjunct of `hlog_bound` holds!
      have ⟨hlog_lt3, he1_add1⟩ : a.log2 < fmt.sigBits + 3 ∧ (a.log2 : Int) + eBase + 1 ≤ fmt.eMax := by
        rcases hlog_bound with ⟨hle, _⟩ | h
        · omega
        · exact h
      simp only [hsh, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
      have hk_le2 : (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat ≤ 2 := by omega
      have hk_pow : 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat ≤ ulp := by
        have : 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hk_le2
        omega
      have ⟨hlo_b, hhi_b⟩ := hdiv_bounds (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat hk_pow
      have ⟨hlo_l, hhi_l⟩ := nat_log2_bounds ha_pos
      have hdiv_lo : 2 ^ fmt.sigBits ≤ a / 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat := by
        apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
        rw [← Nat.pow_add, show fmt.sigBits + (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat = a.log2 by omega]
        exact hlo_l
      have hdiv_hi : a / 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat < 2 ^ (fmt.sigBits + 1) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        rw [← Nat.pow_add, show fmt.sigBits + 1 + (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat = a.log2 + 1 by omega]
        exact hhi_l
      generalize hq_def : (if IEEEFloat.shouldRoundUp rm false
        (a / 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat)
        (a % 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat)
        (2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat) = true
        then a / 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat + 1
        else a / 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat) = q' at hlo_b hhi_b ⊢
      have hq_lo : 2 ^ fmt.sigBits ≤ q' := by rw [← hq_def]; split <;> omega
      have hq_le : q' ≤ 2 ^ (fmt.sigBits + 1) := by rw [← hq_def]; split <;> omega
      by_cases hcarry : q' ≥ 2 ^ fmt.precision
      · have hq_eq : q' = 2 ^ (fmt.sigBits + 1) := by simp only [FloatFormat.precision] at hcarry; omega
        have hnot_ovf : ¬((a.log2 : Int) + eBase + 1 > fmt.eMax) := by omega
        simp only [hcarry, hnot_ovf, ↓reduceIte]
        have hre_lt : ((a.log2 : Int) + eBase + 1 + (fmt.bias : Int)).toNat < fmt.expMask := by
          simp only [FloatFormat.eMax] at he1_add1; omega
        have hre_pos : ((a.log2 : Int) + eBase + 1 + (fmt.bias : Int)).toNat > 0 := by
          simp only [FloatFormat.eMin] at he_ge; omega
        have ⟨hf, hs, hz, hm, he⟩ := hpack_val _ 0 hre_lt (Nat.two_pow_pos _) (Or.inl hre_pos)
        have hre_ne0 : ¬(((a.log2 : Int) + eBase + 1 + (fmt.bias : Int)).toNat = 0) := by omega
        simp only [hre_ne0, ↓reduceIte, Nat.add_zero] at hm he
        have he_eq : (((a.log2 : Int) + eBase + 1 + (fmt.bias : Int)).toNat : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) =
            (a.log2 : Int) + eBase + 1 - (fmt.sigBits : Int) := by omega
        rw [he_eq] at he
        have hpow_eq : 2 ^ fmt.sigBits * 2 ^ ((a.log2 : Int) + eBase + 1 - (fmt.sigBits : Int) - eBase).toNat =
            2 ^ (fmt.sigBits + 1) * 2 ^ (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        refine ⟨hf, hs, hz, ?_, ?_⟩
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (Int.le_refl _) (by omega)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          rw [hpow_eq, ← hq_eq]; exact hlo_b
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (by omega) (Int.le_refl _)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          rw [hpow_eq, ← hq_eq]; exact hhi_b
      · have hnot_ovf : ¬((a.log2 : Int) + eBase > fmt.eMax) := by omega
        simp only [hcarry, hnot_ovf, ↓reduceIte]
        have hre_lt : ((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat < fmt.expMask := by
          simp only [FloatFormat.eMax] at he1_le; omega
        have hre_pos : ((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat > 0 := by
          simp only [FloatFormat.eMin] at he_ge; omega
        have hrs_lt : q' - 2 ^ fmt.sigBits < 2 ^ fmt.sigBits := by
          simp only [FloatFormat.precision] at hcarry
          rw [Nat.pow_succ, Nat.mul_comm] at hcarry; omega
        have ⟨hf, hs, hz, hm, he⟩ := hpack_val _ _ hre_lt hrs_lt (Or.inl hre_pos)
        have hre_ne0 : ¬(((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat = 0) := by omega
        simp only [hre_ne0, ↓reduceIte] at hm he
        have hm_eq : 2 ^ fmt.sigBits + (q' - 2 ^ fmt.sigBits) = q' := by omega
        have he_eq : (((a.log2 : Int) + eBase + (fmt.bias : Int)).toNat : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) =
            (a.log2 : Int) + eBase - (fmt.sigBits : Int) := by omega
        rw [hm_eq] at hm; rw [he_eq] at he
        have hexp : ((a.log2 : Int) + eBase - (fmt.sigBits : Int) - eBase).toNat = (-((fmt.sigBits : Int) - (a.log2 : Int))).toNat := by omega
        refine ⟨hf, hs, hz, ?_, ?_⟩
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (Int.le_refl _) (by omega)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; exact hlo_b
        · rw [hm, he, posRatLe_iff_common _ _ _ _ _ _ eBase (by omega) (Int.le_refl _)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; exact hhi_b

/-- Lifting `roundExact_dyadic_err` to arbitrary positive rationals `(n/d) * 2^e` via `roundExact_mono_pos`! -/
theorem roundExact_scaled_interval (rm : RoundingMode) {n d lo hi ulp : Nat} {e eBase : Int}
    (hn : n > 0) (hd : d > 0)
    (hulp4 : 4 ≤ ulp)
    (hulp_sub : eBase < fmt.eMin - (fmt.sigBits : Int) → 2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ ulp)
    (hlo_ge : ulp ≤ lo)
    (hovf : (hi < 2 ^ (fmt.sigBits + 1) ∧ eBase + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
            (hi < 2 ^ (fmt.sigBits + 3) ∧ eBase + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax))
    (hr_lo : PosRatLe lo 1 eBase n d e) (hr_hi : PosRatLe n d e hi 1 eBase) :
    let z := IEEEFloat.roundExact fmt rm false n d e
    z.isFinite = true ∧ z.sign = false ∧ z.isZero = false ∧
    PosRatLe (lo - ulp) 1 eBase z.toDyadic.2.1 1 z.toDyadic.2.2 ∧
    PosRatLe z.toDyadic.2.1 1 z.toDyadic.2.2 (hi + ulp) 1 eBase := by
  have hlo_le_hi : lo ≤ hi := by
    have htr := posRatLe_trans (by omega) hd (by omega) hr_lo hr_hi
    unfold PosRatLe at htr
    simp only [Int.min_self, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.mul_one] at htr
    exact htr
  have hovf_lo : (lo < 2 ^ (fmt.sigBits + 1) ∧ eBase + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
      (lo < 2 ^ (fmt.sigBits + 3) ∧ eBase + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax) := by
    rcases hovf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
  have h1 := roundExact_dyadic_err (fmt := fmt) rm hulp4 hulp_sub hlo_ge hovf_lo
  have h2 := roundExact_dyadic_err (fmt := fmt) rm hulp4 hulp_sub (by omega) hovf
  have hm1 := roundExact_mono_pos (fmt := fmt) rm (by omega) (by omega) hn hd hr_lo
  have hm2 := roundExact_mono_pos (fmt := fmt) rm hn hd (by omega) (by omega) hr_hi
  generalize hz_def : IEEEFloat.roundExact fmt rm false n d e = z at hm1 hm2 ⊢
  generalize hzlo_def : IEEEFloat.roundExact fmt rm false lo 1 eBase = zlo at h1 hm1
  generalize hzhi_def : IEEEFloat.roundExact fmt rm false hi 1 eBase = zhi at h2 hm2
  dsimp only at h1 h2 ⊢
  have hz_sign : z.sign = false := by rw [← hz_def]; exact roundExact_sign rm false n d e
  have hle1 := (compareNonNaN_same_sign_ne_gt (by rw [h1.2.1, hz_sign])).mp hm1
  have hle2 := (compareNonNaN_same_sign_ne_gt (by rw [hz_sign, h2.2.1])).mp hm2
  simp only [h1.2.1, h1.2.2.1, hz_sign, Bool.false_eq_true, false_and, false_or, ↓reduceIte] at hle1
  simp only [h2.2.1, h2.2.2.1, hz_sign, Bool.false_eq_true, and_false, false_or, ↓reduceIte] at hle2
  have hz_nz : z.isZero = false := by
    unfold IEEEFloat.isZero
    simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    have hlo_nz := h1.2.2.1
    unfold IEEEFloat.isZero at hlo_nz
    simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hlo_nz
    omega
  have hz_fin : z.isFinite = true := by
    unfold IEEEFloat.isFinite
    have hhi_fin := h2.1
    unfold IEEEFloat.isFinite at hhi_fin
    simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne] at hhi_fin ⊢
    have hlt := rawExp_lt zhi
    rw [expMask_eq] at hhi_fin ⊢
    omega
  have hpr1 := (posRatLe_toDyadic_iff h1.1 h1.2.2.1 hz_fin hz_nz).mpr hle1
  have hpr2 := (posRatLe_toDyadic_iff hz_fin hz_nz h2.1 h2.2.2.1).mpr hle2
  exact ⟨hz_fin, hz_sign, hz_nz,
    posRatLe_trans (by omega) (by omega) (by omega) h1.2.2.2.1 hpr1,
    posRatLe_trans (by omega) (by omega) (by omega) hpr2 h2.2.2.2.2⟩

/-! ### 4. Format-Polymorphic Reflected FP Expressions (`FPExpr fmt`) & Sound Interval Evaluator -/

/-- Format-polymorphic AST of floating-point expressions for automatic interval reflection. -/
inductive FPExpr (fmt : FloatFormat) where
  | var         : FPExpr fmt
  | const       : IEEEFloat fmt → FPExpr fmt
  | abs         : FPExpr fmt → FPExpr fmt
  | add         : RoundingMode → FPExpr fmt → FPExpr fmt → FPExpr fmt
  | sub         : RoundingMode → FPExpr fmt → FPExpr fmt → FPExpr fmt
  | mul         : RoundingMode → FPExpr fmt → FPExpr fmt → FPExpr fmt
  | bitSubShift1 : Nat → FPExpr fmt → FPExpr fmt  -- `⟨BitVec.ofNat _ c - (e.bits >>> 1)⟩`

/-- Standard IEEE-754 evaluation of `FPExpr fmt`. -/
def FPExpr.eval {fmt : FloatFormat} : FPExpr fmt → IEEEFloat fmt → IEEEFloat fmt
  | .var, x => x
  | .const c, _ => c
  | .abs e, x => (e.eval x).abs
  | .add rm e₁ e₂, x => IEEEFloat.add rm (e₁.eval x) (e₂.eval x)
  | .sub rm e₁ e₂, x => IEEEFloat.sub rm (e₁.eval x) (e₂.eval x)
  | .mul rm e₁ e₂, x => IEEEFloat.mul rm (e₁.eval x) (e₂.eval x)
  | .bitSubShift1 c e, x => ⟨BitVec.ofNat _ c - ((e.eval x).bits >>> 1)⟩

/-- Convert a positive normal float `c : IEEEFloat fmt` to its exact fixed-point value at scale `2^(sigBits + 1)`
    (returns `none` if `c` is not positive finite non-zero or its exponent is below `-(sigBits + 1)`). -/
def floatToScaled (fmt : FloatFormat) (c : IEEEFloat fmt) : Option Nat :=
  if c.isFinite && !c.sign && !c.isZero then
    let (_, m, e) := c.toDyadic
    let shift : Int := e + ((fmt.sigBits + 1 : Nat) : Int)
    if shift ≥ 0 then some (m <<< shift.toNat)
    else none
  else none

/-- Convert a bit pattern `bits` (with unbiased exponent `e = bits / 2^sigBits ≥ bias - 1`)
    to exact fixed-point at scale `2^(sigBits + 1)`. -/
def bitsToFp (fmt : FloatFormat) (bits : Nat) : Nat :=
  let e := bits / (1 <<< fmt.sigBits)
  let m := (1 <<< fmt.sigBits) + (bits % (1 <<< fmt.sigBits))
  if e ≥ fmt.bias - 1 then m * (1 <<< (e - (fmt.bias - 1)))
  else m / (1 <<< ((fmt.bias - 1) - e))

/-- Format-polymorphic sound interval evaluator for `FPExpr fmt` on a symbolic-scale input
    `x` with parity `p ∈ {0, 1}`, significand range `[mLo, mHi]`, and `s ∈ [sMin, sMax]`. -/
def FPExpr.evalScaled (fmt : FloatFormat) (sMin sMax : Int) (p mLo mHi : Nat) :
    FPExpr fmt → Option SInterval
  | .var =>
    let xLo := if p == 0 then (1 <<< fmt.sigBits) + mLo else 2 * ((1 <<< fmt.sigBits) + mLo)
    let xHi := if p == 0 then (1 <<< fmt.sigBits) + mHi else 2 * ((1 <<< fmt.sigBits) + mHi)
    some ⟨xLo, xHi, 2⟩
  | .const c =>
    match floatToScaled fmt c with
    | some v => some ⟨v, v, 0⟩
    | none => none
  | .abs e => e.evalScaled fmt sMin sMax p mLo mHi
  | .bitSubShift1 c .var =>
    -- Works for ANY magic constant `c` when `yRef = c - (((bias - 1 + p) * 2^sigBits + M) / 2)` stays in `[bias - 1, bias]`!
    let baseE := fmt.bias - 1
    let yBitsHi := c - ((baseE + p) * (1 <<< fmt.sigBits) + mLo) / 2
    let yBitsLo := c - ((baseE + p) * (1 <<< fmt.sigBits) + mHi) / 2
    let yLoE := yBitsLo / (1 <<< fmt.sigBits)
    let yHiE := yBitsHi / (1 <<< fmt.sigBits)
    if (baseE + p) * (1 <<< fmt.sigBits) + mHi ≤ 2 * c &&
       (fmt.expMask * (1 <<< fmt.sigBits)) / 2 ≤ c &&
       c < (1 <<< (fmt.expBits + fmt.sigBits)) &&
       baseE ≤ yLoE && yHiE ≤ fmt.bias &&
       (yLoE : Int) - sMax ≥ 1 && (yHiE : Int) - sMin < (fmt.expMask : Int) then
      some ⟨bitsToFp fmt yBitsLo, bitsToFp fmt yBitsHi, -1⟩
    else none
  | .bitSubShift1 _ _ => none
  | .mul _ e₁ e₂ =>
    match e₁.evalScaled fmt sMin sMax p mLo mHi, e₂.evalScaled fmt sMin sMax p mLo mHi with
    | some I₁, some I₂ =>
      let k := I₁.k + I₂.k
      let P := fmt.sigBits + 1
      let eMinB := linMin k sMin sMax - (P : Int)
      let eMaxB := linMax k sMin sMax - (P : Int)
      let ulp := ulpMargin fmt eMinB
      let lo := (I₁.lo * I₂.lo) / (1 <<< P)
      let hi := (I₁.hi * I₂.hi + (1 <<< P) - 1) / (1 <<< P)
      let okOvf := (hi < 1 <<< (fmt.sigBits + 1) && eMaxB + (fmt.sigBits : Int) ≤ fmt.eMax) ||
                   (hi < 1 <<< (fmt.sigBits + 3) && eMaxB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)
      if ulp ≤ lo && okOvf then some ⟨lo - ulp, hi + ulp, k⟩ else none
    | _, _ => none
  | .add _ e₁ e₂ =>
    match e₁.evalScaled fmt sMin sMax p mLo mHi, e₂.evalScaled fmt sMin sMax p mLo mHi with
    | some I₁, some I₂ =>
      if I₁.k == I₂.k then
        let k := I₁.k
        let P := fmt.sigBits + 1
        let eMinB := linMin k sMin sMax - (P : Int)
        let eMaxB := linMax k sMin sMax - (P : Int)
        let ulp := ulpMargin fmt eMinB
        let lo := I₁.lo + I₂.lo
        let hi := I₁.hi + I₂.hi
        let okOvf := (hi < 1 <<< (fmt.sigBits + 1) && eMaxB + (fmt.sigBits : Int) ≤ fmt.eMax) ||
                     (hi < 1 <<< (fmt.sigBits + 3) && eMaxB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)
        if ulp ≤ lo && okOvf then some ⟨lo - ulp, hi + ulp, k⟩ else none
      else none
    | _, _ => none
  | .sub _ e₁ e₂ =>
    match e₁.evalScaled fmt sMin sMax p mLo mHi, e₂.evalScaled fmt sMin sMax p mLo mHi with
    | some I₁, some I₂ =>
      if I₁.k == I₂.k then
        let k := I₁.k
        let P := fmt.sigBits + 1
        let eMinB := linMin k sMin sMax - (P : Int)
        let eMaxB := linMax k sMin sMax - (P : Int)
        let ulp := ulpMargin fmt eMinB
        if I₂.hi + ulp ≤ I₁.lo && I₂.lo ≤ I₁.hi then
          let lo := I₁.lo - I₂.hi
          let hi := I₁.hi - I₂.lo
          let okOvf := (hi < 1 <<< (fmt.sigBits + 1) && eMaxB + (fmt.sigBits : Int) ≤ fmt.eMax) ||
                       (hi < 1 <<< (fmt.sigBits + 3) && eMaxB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)
          if okOvf then some ⟨lo - ulp, hi + ulp, k⟩ else none
        else none
      else none
    | _, _ => none

/-! ### 5. Machine-Checked Soundness of `FPExpr.evalScaled` (for ALL `[ValidFormat fmt]`) -/

private theorem ulpMargin_ge4 (eMinB : Int) : 4 ≤ ulpMargin fmt eMinB := by
  unfold ulpMargin; exact Nat.le_max_left 4 _

omit hv in
private theorem ulpMargin_sub {eMinB eBase : Int} (hle : eMinB ≤ eBase)
    (hsub : eBase < fmt.eMin - (fmt.sigBits : Int)) :
    2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤ ulpMargin fmt eMinB := by
  unfold ulpMargin
  have hlt : eMinB < fmt.eMin - (fmt.sigBits : Int) := by omega
  simp only [hlt, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : 2 ^ (fmt.eMin - (fmt.sigBits : Int) - eBase).toNat ≤
            2 ^ (fmt.eMin - (fmt.sigBits : Int) - eMinB).toNat :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Soundness of `FPExpr.evalScaled` for ANY `[ValidFormat fmt]`, ANY expression `e : FPExpr fmt`,
    and ANY positive normal `x` with `x.rawExp = (fmt.bias - 1) + p + 2 * s` and `mLo ≤ x.rawSig ≤ mHi`! -/
theorem FPExpr.evalScaled_sound {sMin sMax s : Int} {p mLo mHi : Nat} {x : IEEEFloat fmt}
    (hs_lo : sMin ≤ s) (hs_hi : s ≤ sMax)
    (hpos : x.sign = false) (hnorm : x.isNormal = true)
    (hE_eq : (x.rawExp : Int) = ((fmt.bias - 1 + p : Nat) : Int) + 2 * s)
    (hp : p = 0 ∨ p = 1) (hm_lo : mLo ≤ x.rawSig) (hm_hi : x.rawSig ≤ mHi)
    (hbias_even : (fmt.bias - 1) % 2 = 0) :
    ∀ (e : FPExpr fmt) (I : SInterval),
      e.evalScaled fmt sMin sMax p mLo mHi = some I →
      InScaled s (e.eval x) I := by
  have hE_bounds : 1 ≤ x.rawExp ∧ x.rawExp < fmt.expMask := by
    unfold IEEEFloat.isNormal at hnorm
    simp only [fp_simp, Bool.and_eq_true, bne_iff_ne] at hnorm
    have hlt := rawExp_lt x; rw [expMask_eq] at hnorm ⊢; omega
  have hM_lt : x.rawSig < 2 ^ fmt.sigBits := rawSig_lt x
  have hx_fin : x.isFinite = true := by
    unfold IEEEFloat.isFinite; simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne]; omega
  have hx_nz : x.isZero = false := by
    unfold IEEEFloat.isZero; simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
  have hx_td : x.toDyadic = (false, 2 ^ fmt.sigBits + x.rawSig, (x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int)) := by
    unfold IEEEFloat.toDyadic; simp only [effExp_eq, hpos]
    have hne : (x.rawExp == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hor := nat_shiftLeft_or_eq_add (b := 1) hM_lt
    simp only [Nat.one_mul] at hor
    exact Prod.ext rfl (Prod.ext hor rfl)
  have hbias_pos := bias_pos (fmt := fmt)
  intro e
  induction e with
  | var =>
    intro I hI
    simp only [FPExpr.evalScaled, Option.some.injEq] at hI
    subst hI
    refine ⟨hx_fin, hpos, hx_nz, ?_, ?_⟩
    · rcases hp with hp0 | hp1
      · simp only [hp0, beq_self_eq_true, ↓reduceIte, FPExpr.eval, hx_td, Nat.shiftLeft_eq, Nat.one_mul]
        rw [posRatLe_iff_common _ _ _ _ _ _ (2 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
        have hexp : ((x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) - (2 * s - ((fmt.sigBits + 1 : Nat) : Int))).toNat = 0 := by omega
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; omega
      · simp only [hp1, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          FPExpr.eval, hx_td, Nat.shiftLeft_eq, Nat.one_mul]
        rw [posRatLe_iff_common _ _ _ _ _ _ (2 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
        have hexp : ((x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) - (2 * s - ((fmt.sigBits + 1 : Nat) : Int))).toNat = 1 := by omega
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; omega
    · rcases hp with hp0 | hp1
      · simp only [hp0, beq_self_eq_true, ↓reduceIte, FPExpr.eval, hx_td, Nat.shiftLeft_eq, Nat.one_mul]
        rw [posRatLe_iff_common _ _ _ _ _ _ (2 * s - ((fmt.sigBits + 1 : Nat) : Int)) (by omega) (Int.le_refl _)]
        have hexp : ((x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) - (2 * s - ((fmt.sigBits + 1 : Nat) : Int))).toNat = 0 := by omega
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; omega
      · simp only [hp1, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          FPExpr.eval, hx_td, Nat.shiftLeft_eq, Nat.one_mul]
        rw [posRatLe_iff_common _ _ _ _ _ _ (2 * s - ((fmt.sigBits + 1 : Nat) : Int)) (by omega) (Int.le_refl _)]
        have hexp : ((x.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int) - (2 * s - ((fmt.sigBits + 1 : Nat) : Int))).toNat = 1 := by omega
        simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, hexp]; omega
  | const c =>
    intro I hI
    simp only [FPExpr.evalScaled] at hI
    cases hfc : floatToScaled fmt c with
    | none => simp [hfc] at hI
    | some v =>
      simp only [hfc, Option.some.injEq] at hI
      subst hI
      unfold floatToScaled at hfc
      split at hfc
      · rename_i hc_ok
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc_ok
        rcases hc_ok with ⟨⟨hc_fin, hc_sign⟩, hc_nz⟩
        dsimp only at hfc
        split at hfc
        · rename_i hsh
          simp only [Option.some.injEq] at hfc
          subst hfc
          have hsh' : c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int) ≥ 0 := hsh
          refine ⟨hc_fin, hc_sign, hc_nz, ?_, ?_⟩
          · simp only [FPExpr.eval, Int.zero_mul, Int.zero_sub, Nat.shiftLeft_eq]
            rw [posRatLe_iff_common _ _ _ _ _ _ (-((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
            simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
            have : (c.toDyadic.2.2 - -((fmt.sigBits + 1 : Nat) : Int)).toNat = (c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int)).toNat := by omega
            rw [this]; exact Nat.le_refl _
          · simp only [FPExpr.eval, Int.zero_mul, Int.zero_sub, Nat.shiftLeft_eq]
            rw [posRatLe_iff_common _ _ _ _ _ _ (-((fmt.sigBits + 1 : Nat) : Int)) (by omega) (Int.le_refl _)]
            simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
            have : (c.toDyadic.2.2 - -((fmt.sigBits + 1 : Nat) : Int)).toNat = (c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int)).toNat := by omega
            rw [this]; exact Nat.le_refl _
        · simp at hfc
      · simp at hfc
  | abs e ih =>
    intro I hI
    have he := ih I hI
    have habs : (e.eval x).abs = e.eval x := by
      apply ext_fields <;> simp only [fp_simp, he.2.1]
    simp only [FPExpr.eval, habs]; exact he
  | bitSubShift1 c e _ =>
    intro I hI
    cases e with
    | var =>
      simp only [FPExpr.evalScaled] at hI
      split at hI
      · rename_i hcond
        simp only [Option.some.injEq] at hI
        subst hI
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
        simp only [Nat.shiftLeft_eq, Nat.one_mul] at h1 h2 h3 h4 h5 h6 h7 ⊢
        let y0 : IEEEFloat fmt := ⟨BitVec.ofNat _ c - (x.bits >>> 1)⟩
        have hx_bits : x.bits.toNat = x.rawExp * 2 ^ fmt.sigBits + x.rawSig := by
          have hdec := bits_toNat_decomp x
          simp only [hpos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec; exact hdec
        have hshr : (x.bits >>> 1).toNat = (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2 := by
          rw [BitVec.toNat_ushiftRight, hx_bits, Nat.shiftRight_eq_div_pow]
        have htot_eq : 2 ^ fmt.totalBits = 2 * 2 ^ (fmt.expBits + fmt.sigBits) := by
          rw [totalBits_eq, show 1 + fmt.expBits + fmt.sigBits = (fmt.expBits + fmt.sigBits) + 1 by omega,
              Nat.pow_succ, Nat.mul_comm]
        have hshr_le_c : (x.bits >>> 1).toNat ≤ c := by
          rw [hshr]
          have : x.rawExp * 2 ^ fmt.sigBits + x.rawSig < fmt.expMask * 2 ^ fmt.sigBits := by
            have h1' : (x.rawExp + 1) * 2 ^ fmt.sigBits ≤ fmt.expMask * 2 ^ fmt.sigBits :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          omega
        have hy0_bits : y0.bits.toNat = c - (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2 := by
          change (BitVec.ofNat fmt.totalBits c - (x.bits >>> 1)).toNat = _
          have hc_mod : c % 2 ^ fmt.totalBits = c := Nat.mod_eq_of_lt (by rw [htot_eq]; omega)
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hc_mod, hshr]
          have hpow_ge : (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2 ≤ c := by rw [← hshr]; exact hshr_le_c
          have : (2 ^ fmt.totalBits - (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2 + c) % 2 ^ fmt.totalBits =
                 (2 ^ fmt.totalBits + (c - (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2)) % 2 ^ fmt.totalBits := by
            congr 1; rw [htot_eq]; omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [htot_eq]; omega)]
        have hy0_pos : y0.sign = false := by
          have hdec := bits_toNat_decomp y0
          cases hs : y0.sign
          · rfl
          · simp only [hs, ↓reduceIte] at hdec; omega
        have hy0_re_rs : y0.rawExp = y0.bits.toNat / 2 ^ fmt.sigBits ∧ y0.rawSig = y0.bits.toNat % 2 ^ fmt.sigBits := by
          have hdec := bits_toNat_decomp y0
          simp only [hy0_pos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
          have hrs := rawSig_lt y0
          have hpow_pos := Nat.two_pow_pos fmt.sigBits
          constructor
          · rw [hdec, Nat.mul_comm y0.rawExp, Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hrs, Nat.add_zero]
          · rw [hdec, Nat.mul_comm y0.rawExp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrs]
        let yRef : Nat := c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + x.rawSig) / 2
        have hy_shift : (y0.bits.toNat : Int) + s * ((2 ^ fmt.sigBits : Nat) : Int) = (yRef : Int) := by
          rw [hy0_bits]; dsimp only [yRef]
          have h2k : ((x.rawExp * 2 ^ fmt.sigBits + x.rawSig : Nat) : Int) =
              (((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + x.rawSig : Nat) : Int) + (s * ((2 ^ fmt.sigBits : Nat) : Int)) * 2 := by
            have hmul := congrArg (fun z : Int => z * ((2 ^ fmt.sigBits : Nat) : Int)) hE_eq
            dsimp only at hmul
            rw [Int.add_mul, ← Int.natCast_mul, ← Int.natCast_mul] at hmul
            rw [Int.natCast_add, Int.natCast_add, hmul]
            have hcomm : 2 * s * ((2 ^ fmt.sigBits : Nat) : Int) = (s * ((2 ^ fmt.sigBits : Nat) : Int)) * 2 := by ac_rfl
            omega
          have hdiv_int := congrArg (fun z : Int => z / 2) h2k
          dsimp only at hdiv_int
          rw [Int.add_mul_ediv_right _ _ (by omega : (2 : Int) ≠ 0)] at hdiv_int
          have hle_ref : ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + x.rawSig) / 2 ≤ c := by
            have : (fmt.bias - 1 + p) * 2 ^ fmt.sigBits + x.rawSig ≤ (fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi := by omega
            omega
          have hle_y0 : (x.rawExp * 2 ^ fmt.sigBits + x.rawSig) / 2 ≤ c := by rw [← hshr]; exact hshr_le_c
          omega
        have hy_ref_bounds :
            c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2 ≤ yRef ∧
            yRef ≤ c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2 := by
          dsimp only [yRef]; constructor <;> omega
        have hyRef_re : fmt.bias - 1 ≤ yRef / 2 ^ fmt.sigBits ∧ yRef / 2 ^ fmt.sigBits ≤ fmt.bias := by
          have h1' := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) hy_ref_bounds.1
          have h2' := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) hy_ref_bounds.2
          omega
        have hy0_re_rel : (y0.rawExp : Int) + s = ((yRef / 2 ^ fmt.sigBits : Nat) : Int) ∧
            y0.rawSig = yRef % 2 ^ fmt.sigBits := by
          have hdm1 := Nat.div_add_mod y0.bits.toNat (2 ^ fmt.sigBits)
          have hdm2 := Nat.div_add_mod yRef (2 ^ fmt.sigBits)
          have hm1 := Nat.mod_lt y0.bits.toNat (Nat.two_pow_pos fmt.sigBits)
          have hm2 := Nat.mod_lt yRef (Nat.two_pow_pos fmt.sigBits)
          rw [← hy0_re_rs.1, ← hy0_re_rs.2] at hdm1
          rw [← hy0_re_rs.2] at hm1
          have hmul_eq : (((y0.rawExp : Int) + s) - ((yRef / 2 ^ fmt.sigBits : Nat) : Int)) * ((2 ^ fmt.sigBits : Nat) : Int) =
              ((yRef % 2 ^ fmt.sigBits : Nat) : Int) - (y0.rawSig : Int) := by
            rw [Int.sub_mul, Int.add_mul, ← Int.natCast_mul, ← Int.natCast_mul]
            rw [Nat.mul_comm] at hdm1 hdm2
            omega
          have hdiff0 : (y0.rawExp : Int) + s = ((yRef / 2 ^ fmt.sigBits : Nat) : Int) := by
            by_cases h : (y0.rawExp : Int) + s = ((yRef / 2 ^ fmt.sigBits : Nat) : Int)
            · exact h
            · by_cases hgt : (y0.rawExp : Int) + s > ((yRef / 2 ^ fmt.sigBits : Nat) : Int)
              · have : 1 * ((2 ^ fmt.sigBits : Nat) : Int) ≤ (((y0.rawExp : Int) + s) - ((yRef / 2 ^ fmt.sigBits : Nat) : Int)) * ((2 ^ fmt.sigBits : Nat) : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              · have : (((y0.rawExp : Int) + s) - ((yRef / 2 ^ fmt.sigBits : Nat) : Int)) * ((2 ^ fmt.sigBits : Nat) : Int) ≤ (-1) * ((2 ^ fmt.sigBits : Nat) : Int) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
          rw [hdiff0, Int.sub_self, Int.zero_mul] at hmul_eq
          exact ⟨hdiff0, by omega⟩
        have hy0_re_bounds : 1 ≤ y0.rawExp ∧ y0.rawExp < fmt.expMask := by
          have h1' := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) hy_ref_bounds.1
          have h2' := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) hy_ref_bounds.2
          omega
        have hy0_fin : y0.isFinite = true := by
          unfold IEEEFloat.isFinite; simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne]; omega
        have hy0_nz : y0.isZero = false := by
          unfold IEEEFloat.isZero; simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
        have hy0_td : y0.toDyadic = (false, 2 ^ fmt.sigBits + y0.rawSig, (y0.rawExp : Int) - (fmt.bias : Int) - (fmt.sigBits : Int)) := by
          unfold IEEEFloat.toDyadic; simp only [effExp_eq, hy0_pos]
          have hne : (y0.rawExp == 0) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hor := nat_shiftLeft_or_eq_add (b := 1) (rawSig_lt y0)
          simp only [Nat.one_mul] at hor
          exact Prod.ext rfl (Prod.ext hor rfl)
        have hbitsToFp_mono : ∀ b₁ b₂ : Nat,
            fmt.bias - 1 ≤ b₁ / 2 ^ fmt.sigBits → b₁ ≤ b₂ → b₂ / 2 ^ fmt.sigBits ≤ fmt.bias →
            bitsToFp fmt b₁ ≤ bitsToFp fmt b₂ := by
          intro b₁ b₂ h1' h12 h2'
          unfold bitsToFp
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          have he1 : b₁ / 2 ^ fmt.sigBits = fmt.bias - 1 ∨ b₁ / 2 ^ fmt.sigBits = fmt.bias := by
            have := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) h12; omega
          have he2 : b₂ / 2 ^ fmt.sigBits = fmt.bias - 1 ∨ b₂ / 2 ^ fmt.sigBits = fmt.bias := by
            have := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) h12; omega
          have hdm1 := Nat.div_add_mod b₁ (2 ^ fmt.sigBits)
          have hdm2 := Nat.div_add_mod b₂ (2 ^ fmt.sigBits)
          rw [Nat.mul_comm] at hdm1 hdm2
          have hm1 := Nat.mod_lt b₁ (Nat.two_pow_pos fmt.sigBits)
          have hm2 := Nat.mod_lt b₂ (Nat.two_pow_pos fmt.sigBits)
          rcases he1 with e1 | e1 <;> rcases he2 with e2 | e2
          · rw [e1, e2]; simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
            rw [e1] at hdm1; rw [e2] at hdm2; omega
          · rw [e1, e2]; simp only [Nat.le_refl, show fmt.bias ≥ fmt.bias - 1 by omega, ↓reduceIte,
              Nat.sub_self, show fmt.bias - (fmt.bias - 1) = 1 by omega, Nat.pow_zero, Nat.pow_one, Nat.mul_one]
            omega
          · rw [e1] at hdm1; rw [e2] at hdm2
            have : (fmt.bias - 1 + 1) * 2 ^ fmt.sigBits = fmt.bias * 2 ^ fmt.sigBits := by congr 1; omega
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · rw [e1, e2]; simp only [show fmt.bias ≥ fmt.bias - 1 by omega, ↓reduceIte,
              show fmt.bias - (fmt.bias - 1) = 1 by omega, Nat.pow_one]
            rw [e1] at hdm1; rw [e2] at hdm2; omega
        have hle1 := hbitsToFp_mono _ _ h4 hy_ref_bounds.1 hyRef_re.2
        have hle2 := hbitsToFp_mono _ _ hyRef_re.1 hy_ref_bounds.2 h5
        have hy_exact : PosRatEq (bitsToFp fmt yRef) 1 (-1 * s - ((fmt.sigBits + 1 : Nat) : Int))
            y0.toDyadic.2.1 1 y0.toDyadic.2.2 := by
          rw [hy0_td]; dsimp only
          unfold bitsToFp
          simp only [Nat.shiftLeft_eq, Nat.one_mul, hyRef_re.1, ↓reduceIte, hy0_re_rel.2]
          rw [posRatEq_iff_common _ _ _ _ _ _ (-1 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero]
          congr 2; omega
        refine ⟨hy0_fin, hy0_pos, hy0_nz, ?_, ?_⟩
        · simp only [FPExpr.eval]
          change PosRatLe _ 1 _ y0.toDyadic.2.1 1 y0.toDyadic.2.2
          rw [posRatLe_iff_common _ _ _ _ _ _ (-1 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by rw [hy0_td]; dsimp only; omega)]
          have heq := (posRatEq_iff_common _ _ _ _ _ _ (-1 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by rw [hy0_td]; dsimp only; omega)).mp hy_exact
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at heq ⊢
          omega
        · simp only [FPExpr.eval]
          change PosRatLe y0.toDyadic.2.1 1 y0.toDyadic.2.2 _ 1 _
          rw [posRatLe_iff_common _ _ _ _ _ _ (-1 * s - ((fmt.sigBits + 1 : Nat) : Int)) (by rw [hy0_td]; dsimp only; omega) (Int.le_refl _)]
          have heq := (posRatEq_iff_common _ _ _ _ _ _ (-1 * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by rw [hy0_td]; dsimp only; omega)).mp hy_exact
          simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at heq ⊢
          omega
      · simp at hI
    | const _ | abs _ | add _ _ _ | sub _ _ _ | mul _ _ _ | bitSubShift1 _ _ =>
      simp [FPExpr.evalScaled] at hI
  | mul rm e₁ e₂ ih₁ ih₂ =>
    intro I hI
    simp only [FPExpr.evalScaled] at hI
    cases h1 : e₁.evalScaled fmt sMin sMax p mLo mHi with
    | none => simp [h1] at hI
    | some I₁ =>
      cases h2 : e₂.evalScaled fmt sMin sMax p mLo mHi with
      | none => simp [h1, h2] at hI
      | some I₂ =>
        simp only [h1, h2] at hI
        split at hI
        · rename_i hcond
          simp only [Option.some.injEq] at hI
          subst hI
          have hu := ih₁ I₁ h1
          have hv := ih₂ I₂ h2
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hcond
          rcases hcond with ⟨hlo_ulp, hovf⟩
          have hu_nan : (e₁.eval x).isNaN = false := by
            have := isFinite_iff_not_nan_and_not_inf (e₁.eval x); rw [hu.1] at this
            cases h : (e₁.eval x).isNaN
            · rfl
            · rw [h] at this; simp at this
          have hu_inf : (e₁.eval x).isInf = false := by
            have := isFinite_iff_not_nan_and_not_inf (e₁.eval x); rw [hu.1, hu_nan] at this
            cases h : (e₁.eval x).isInf
            · rfl
            · rw [h] at this; simp at this
          have hv_nan : (e₂.eval x).isNaN = false := by
            have := isFinite_iff_not_nan_and_not_inf (e₂.eval x); rw [hv.1] at this
            cases h : (e₂.eval x).isNaN
            · rfl
            · rw [h] at this; simp at this
          have hv_inf : (e₂.eval x).isInf = false := by
            have := isFinite_iff_not_nan_and_not_inf (e₂.eval x); rw [hv.1, hv_nan] at this
            cases h : (e₂.eval x).isInf
            · rfl
            · rw [h] at this; simp at this
          simp only [FPExpr.eval]
          rw [mul_fin_fin rm hu_nan hu_inf hu.2.2.1 hv_nan hv_inf hv.2.2.1, hu.2.1, hv.2.1]
          simp only [bne_self_eq_false]
          have hlin_lo := linMin_le (k := I₁.k + I₂.k) hs_lo hs_hi
          have hlin_hi := le_linMax (k := I₁.k + I₂.k) hs_lo hs_hi
          have hadd_s : (I₁.k + I₂.k) * s = I₁.k * s + I₂.k * s := Int.add_mul _ _ _
          have hlo_le_hi : (I₁.lo * I₂.lo) / 2 ^ (fmt.sigBits + 1) ≤ (I₁.hi * I₂.hi + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) := by
            have h1le : I₁.lo ≤ I₁.hi := by
              have h := posRatLe_trans (by omega) (by omega) (by omega) hu.2.2.2.1 hu.2.2.2.2
              rw [posRatLe_iff_common _ _ _ _ _ _ (I₁.k * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (Int.le_refl _)] at h
              simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at h; exact h
            have h2le : I₂.lo ≤ I₂.hi := by
              have h := posRatLe_trans (by omega) (by omega) (by omega) hv.2.2.2.1 hv.2.2.2.2
              rw [posRatLe_iff_common _ _ _ _ _ _ (I₂.k * s - ((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (Int.le_refl _)] at h
              simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero] at h; exact h
            have hmul_le := Nat.mul_le_mul h1le h2le
            exact Nat.div_le_div_right (by have := Nat.two_pow_pos (fmt.sigBits + 1); omega)
          have hovf' : ((I₁.hi * I₂.hi + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 1) ∧
              (I₁.k + I₂.k) * s - ((fmt.sigBits + 1 : Nat) : Int) + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
              ((I₁.hi * I₂.hi + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 3) ∧
              (I₁.k + I₂.k) * s - ((fmt.sigBits + 1 : Nat) : Int) + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax) := by
            rcases hovf with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inl ⟨a, by omega⟩
            · exact Or.inr ⟨a, by omega⟩
          have hres := roundExact_scaled_interval (fmt := fmt) (d := 1) rm
            (Nat.mul_pos (toDyadic_mantissa_pos hu.1 hu.2.2.1) (toDyadic_mantissa_pos hv.1 hv.2.2.1))
            (by omega)
            (ulpMargin_ge4 _)
            (ulpMargin_sub (by omega))
            hlo_ulp hovf'
            (by
              have hu1 := hu.2.2.2.1; have hv1 := hv.2.2.2.1
              let P := fmt.sigBits + 1
              let q₁ := min (I₁.k * s - (P : Int)) (e₁.eval x).toDyadic.2.2
              let q₂ := min (I₂.k * s - (P : Int)) (e₂.eval x).toDyadic.2.2
              rw [posRatLe_iff_common _ _ _ _ _ _ q₁ (by omega) (by omega)] at hu1
              rw [posRatLe_iff_common _ _ _ _ _ _ q₂ (by omega) (by omega)] at hv1
              simp only [Nat.mul_one] at hu1 hv1
              have hq_le1 : q₁ + q₂ ≤ (I₁.k + I₂.k) * s - (P : Int) := by dsimp only [q₁, q₂, P]; omega
              have hq_le2 : q₁ + q₂ ≤ (e₁.eval x).toDyadic.2.2 + (e₂.eval x).toDyadic.2.2 := by dsimp only [q₁, q₂]; omega
              rw [posRatLe_iff_common _ _ _ _ _ _ (q₁ + q₂) hq_le1 hq_le2]
              simp only [Nat.mul_one]
              have hdiv : ((I₁.lo * I₂.lo) / 2 ^ P) * 2 ^ P ≤ I₁.lo * I₂.lo := by
                rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
              have hprod := Nat.mul_le_mul hu1 hv1
              have h2p : 2 ^ ((I₁.k + I₂.k) * s - (P : Int) - (q₁ + q₂)).toNat =
                  2 ^ ((I₁.k * s - (P : Int) - q₁).toNat + (I₂.k * s - (P : Int) - q₂).toNat) * 2 ^ P := by
                rw [← Nat.pow_add]; congr 1; rw [Int.add_mul]; omega
              have heuv : ((e₁.eval x).toDyadic.2.2 + (e₂.eval x).toDyadic.2.2 - (q₁ + q₂)).toNat =
                  ((e₁.eval x).toDyadic.2.2 - q₁).toNat + ((e₂.eval x).toDyadic.2.2 - q₂).toNat := by omega
              rw [h2p, heuv]
              rw [Nat.pow_add (m := (I₁.k * s - (P : Int) - q₁).toNat), Nat.pow_add (m := ((e₁.eval x).toDyadic.2.2 - q₁).toNat)]
              calc (I₁.lo * I₂.lo) / 2 ^ P * (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat * 2 ^ P)
                  = ((I₁.lo * I₂.lo) / 2 ^ P * 2 ^ P) * (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := by ac_rfl
                _ ≤ (I₁.lo * I₂.lo) * (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := Nat.mul_le_mul_right _ hdiv
                _ = (I₁.lo * 2 ^ (I₁.k * s - (P : Int) - q₁).toNat) * (I₂.lo * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := by ac_rfl
                _ ≤ ((e₁.eval x).toDyadic.2.1 * 2 ^ ((e₁.eval x).toDyadic.2.2 - q₁).toNat) *
                    ((e₂.eval x).toDyadic.2.1 * 2 ^ ((e₂.eval x).toDyadic.2.2 - q₂).toNat) := hprod
                _ = (e₁.eval x).toDyadic.2.1 * (e₂.eval x).toDyadic.2.1 *
                    (2 ^ ((e₁.eval x).toDyadic.2.2 - q₁).toNat * 2 ^ ((e₂.eval x).toDyadic.2.2 - q₂).toNat) := by ac_rfl)
            (by
              have hu2 := hu.2.2.2.2; have hv2 := hv.2.2.2.2
              let P := fmt.sigBits + 1
              let q₁ := min (I₁.k * s - (P : Int)) (e₁.eval x).toDyadic.2.2
              let q₂ := min (I₂.k * s - (P : Int)) (e₂.eval x).toDyadic.2.2
              rw [posRatLe_iff_common _ _ _ _ _ _ q₁ (by omega) (by omega)] at hu2
              rw [posRatLe_iff_common _ _ _ _ _ _ q₂ (by omega) (by omega)] at hv2
              simp only [Nat.mul_one] at hu2 hv2
              have hq_le1 : q₁ + q₂ ≤ (e₁.eval x).toDyadic.2.2 + (e₂.eval x).toDyadic.2.2 := by dsimp only [q₁, q₂]; omega
              have hq_le2 : q₁ + q₂ ≤ (I₁.k + I₂.k) * s - (P : Int) := by dsimp only [q₁, q₂, P]; omega
              rw [posRatLe_iff_common _ _ _ _ _ _ (q₁ + q₂) hq_le1 hq_le2]
              simp only [Nat.mul_one]
              have hdiv : I₁.hi * I₂.hi ≤ ((I₁.hi * I₂.hi + 2 ^ P - 1) / 2 ^ P) * 2 ^ P := by
                have hdm := Nat.div_add_mod (I₁.hi * I₂.hi + 2 ^ P - 1) (2 ^ P)
                have hml := Nat.mod_lt (I₁.hi * I₂.hi + 2 ^ P - 1) (Nat.two_pow_pos P)
                rw [Nat.mul_comm] at hdm; omega
              have hprod := Nat.mul_le_mul hu2 hv2
              have h2p : 2 ^ ((I₁.k + I₂.k) * s - (P : Int) - (q₁ + q₂)).toNat =
                  2 ^ ((I₁.k * s - (P : Int) - q₁).toNat + (I₂.k * s - (P : Int) - q₂).toNat) * 2 ^ P := by
                rw [← Nat.pow_add]; congr 1; rw [Int.add_mul]; omega
              have heuv : ((e₁.eval x).toDyadic.2.2 + (e₂.eval x).toDyadic.2.2 - (q₁ + q₂)).toNat =
                  ((e₁.eval x).toDyadic.2.2 - q₁).toNat + ((e₂.eval x).toDyadic.2.2 - q₂).toNat := by omega
              rw [h2p, heuv]
              rw [Nat.pow_add (m := (I₁.k * s - (P : Int) - q₁).toNat), Nat.pow_add (m := ((e₁.eval x).toDyadic.2.2 - q₁).toNat)]
              calc (e₁.eval x).toDyadic.2.1 * (e₂.eval x).toDyadic.2.1 *
                    (2 ^ ((e₁.eval x).toDyadic.2.2 - q₁).toNat * 2 ^ ((e₂.eval x).toDyadic.2.2 - q₂).toNat)
                  = ((e₁.eval x).toDyadic.2.1 * 2 ^ ((e₁.eval x).toDyadic.2.2 - q₁).toNat) *
                    ((e₂.eval x).toDyadic.2.1 * 2 ^ ((e₂.eval x).toDyadic.2.2 - q₂).toNat) := by ac_rfl
                _ ≤ (I₁.hi * 2 ^ (I₁.k * s - (P : Int) - q₁).toNat) * (I₂.hi * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := hprod
                _ = (I₁.hi * I₂.hi) * (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := by ac_rfl
                _ ≤ (((I₁.hi * I₂.hi + 2 ^ P - 1) / 2 ^ P) * 2 ^ P) *
                    (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat) := Nat.mul_le_mul_right _ hdiv
                _ = (I₁.hi * I₂.hi + 2 ^ P - 1) / 2 ^ P *
                    (2 ^ (I₁.k * s - (P : Int) - q₁).toNat * 2 ^ (I₂.k * s - (P : Int) - q₂).toNat * 2 ^ P) := by ac_rfl)
          simpa [InScaled, Nat.shiftLeft_eq, Nat.one_mul] using hres
        · simp at hI
  | add rm e₁ e₂ ih₁ ih₂ =>
    intro I hI
    simp only [FPExpr.evalScaled] at hI
    cases h1 : e₁.evalScaled fmt sMin sMax p mLo mHi with
    | none => simp [h1] at hI
    | some I₁ =>
      cases h2 : e₂.evalScaled fmt sMin sMax p mLo mHi with
      | none => simp [h1, h2] at hI
      | some I₂ =>
        simp only [h1, h2] at hI
        split at hI
        · rename_i hk_eq
          have hk : I₁.k = I₂.k := beq_iff_eq.mp hk_eq
          split at hI
          · rename_i hcond
            simp only [Option.some.injEq] at hI
            subst hI
            have hu := ih₁ I₁ h1
            have hv := ih₂ I₂ h2
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hcond
            rcases hcond with ⟨hlo_ulp, hovf⟩
            simp only [FPExpr.eval]
            rw [add_fin_fin rm hu.1 hu.2.2.1 hv.1 hv.2.2.1]
            have hu_sv : signedVal (e₁.eval x) = ((e₁.eval x).toDyadic.2.1 : Int) := by
              unfold signedVal; rw [hu.2.1]; simp
            have hv_sv : signedVal (e₂.eval x) = ((e₂.eval x).toDyadic.2.1 : Int) := by
              unfold signedVal; rw [hv.2.1]; simp
            rw [hu_sv, hv_sv]
            have hmu := toDyadic_mantissa_pos hu.1 hu.2.2.1
            have hmv := toDyadic_mantissa_pos hv.1 hv.2.2.1
            let m := min (e₁.eval x).toDyadic.2.2 (e₂.eval x).toDyadic.2.2
            have hsum_pos : (((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                ((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)) > 0 := by
              have h1' : (0 : Int) < ((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) :=
                Int.mul_pos (by omega) (by have := Nat.two_pow_pos ((e₁.eval x).toDyadic.2.2 - m).toNat; omega)
              have h2' : (0 : Int) < ((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) :=
                Int.mul_pos (by omega) (by have := Nat.two_pow_pos ((e₂.eval x).toDyadic.2.2 - m).toNat; omega)
              omega
            let sv : Int := ((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                ((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)
            change InScaled s (roundSigned fmt rm sv m) _
            unfold roundSigned
            have hne0 : (sv == 0) = false := beq_false_of_ne (by omega)
            have hnotlt : ¬(sv < 0) := by omega
            simp only [hne0, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hlin_lo := linMin_le (k := I₁.k) hs_lo hs_hi
            have hlin_hi := le_linMax (k := I₁.k) hs_lo hs_hi
            let eB : Int := I₁.k * s - ((fmt.sigBits + 1 : Nat) : Int)
            have hovf' : (I₁.hi + I₂.hi < 2 ^ (fmt.sigBits + 1) ∧ eB + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
                (I₁.hi + I₂.hi < 2 ^ (fmt.sigBits + 3) ∧ eB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax) := by
              rcases hovf with ⟨a, b⟩ | ⟨a, b⟩
              · exact Or.inl ⟨a, by omega⟩
              · exact Or.inr ⟨a, by omega⟩
            let q := min eB m
            have hu_lo := hu.2.2.2.1; have hu_hi := hu.2.2.2.2
            have hv_lo := hv.2.2.2.1; have hv_hi := hv.2.2.2.2
            rw [← hk] at hv_lo hv_hi
            rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)] at hu_lo hu_hi hv_lo hv_hi
            simp only [Nat.mul_one] at hu_lo hu_hi hv_lo hv_hi
            exact roundExact_scaled_interval (fmt := fmt) (n := sv.natAbs) (d := 1) (e := m)
              (lo := I₁.lo + I₂.lo) (hi := I₁.hi + I₂.hi) (eBase := eB) rm (by omega) (by omega)
              (ulpMargin_ge4 _) (ulpMargin_sub (by omega)) hlo_ulp hovf'
              (by
                rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                simp only [Nat.mul_one]
                apply Int.ofNat_le.mp
                rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
                dsimp only [sv]
                rw [Int.add_mul, int_mul_two_pow_mul_two_pow, int_mul_two_pow_mul_two_pow]
                have ha1 : ((e₁.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₁.eval x).toDyadic.2.2 - q).toNat := by omega
                have ha2 : ((e₂.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₂.eval x).toDyadic.2.2 - q).toNat := by omega
                rw [ha1, ha2, Int.natCast_add, Int.add_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                have h1i := Int.ofNat_le.mpr hu_lo
                have h2i := Int.ofNat_le.mpr hv_lo
                dsimp only [eB]
                omega)
              (by
                rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                simp only [Nat.mul_one]
                apply Int.ofNat_le.mp
                rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
                dsimp only [sv]
                rw [Int.add_mul, int_mul_two_pow_mul_two_pow, int_mul_two_pow_mul_two_pow]
                have ha1 : ((e₁.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₁.eval x).toDyadic.2.2 - q).toNat := by omega
                have ha2 : ((e₂.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₂.eval x).toDyadic.2.2 - q).toNat := by omega
                rw [ha1, ha2, Int.natCast_add, Int.add_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                have h1i := Int.ofNat_le.mpr hu_hi
                have h2i := Int.ofNat_le.mpr hv_hi
                dsimp only [eB]
                omega)
          · simp at hI
        · simp at hI
  | sub rm e₁ e₂ ih₁ ih₂ =>
    intro I hI
    simp only [FPExpr.evalScaled] at hI
    cases h1 : e₁.evalScaled fmt sMin sMax p mLo mHi with
    | none => simp [h1] at hI
    | some I₁ =>
      cases h2 : e₂.evalScaled fmt sMin sMax p mLo mHi with
      | none => simp [h1, h2] at hI
      | some I₂ =>
        simp only [h1, h2] at hI
        split at hI
        · rename_i hk_eq
          have hk : I₁.k = I₂.k := beq_iff_eq.mp hk_eq
          split at hI
          · rename_i hsub_ok
            split at hI
            · rename_i hovf
              simp only [Option.some.injEq] at hI
              subst hI
              have hu := ih₁ I₁ h1
              have hv := ih₂ I₂ h2
              simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hsub_ok hovf
              rcases hsub_ok with ⟨hhi_lo, hlo_hi⟩
              simp only [FPExpr.eval]
              rw [sub_def, add_fin_fin rm hu.1 hu.2.2.1 (by simp only [fp_simp, hv.1]) (by simp only [fp_simp, hv.2.2.1])]
              simp only [fp_simp]
              have hu_sv : signedVal (e₁.eval x) = ((e₁.eval x).toDyadic.2.1 : Int) := by
                unfold signedVal; rw [hu.2.1]; simp
              have hv_sv : signedVal (e₂.eval x) = ((e₂.eval x).toDyadic.2.1 : Int) := by
                unfold signedVal; rw [hv.2.1]; simp
              rw [hu_sv, hv_sv]
              have hlin_lo := linMin_le (k := I₁.k) hs_lo hs_hi
              have hlin_hi := le_linMax (k := I₁.k) hs_lo hs_hi
              let eB : Int := I₁.k * s - ((fmt.sigBits + 1 : Nat) : Int)
              let m := min (e₁.eval x).toDyadic.2.2 (e₂.eval x).toDyadic.2.2
              let q := min eB m
              have hu_lo := hu.2.2.2.1; have hu_hi := hu.2.2.2.2
              have hv_lo := hv.2.2.2.1; have hv_hi := hv.2.2.2.2
              rw [← hk] at hv_lo hv_hi
              rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)] at hu_lo hu_hi hv_lo hv_hi
              simp only [Nat.mul_one] at hu_lo hu_hi hv_lo hv_hi
              have hulp4 : 4 ≤ ulpMargin fmt (linMin I₁.k sMin sMax - ((fmt.sigBits + 1 : Nat) : Int)) := ulpMargin_ge4 _
              have hsum_pos : (((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                  -((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)) > 0 := by
                have hmul : ((((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                    -((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)) *
                    ((2 ^ (m - q).toNat : Nat) : Int)) > 0 := by
                  rw [Int.add_mul, int_mul_two_pow_mul_two_pow, int_mul_two_pow_mul_two_pow]
                  have ha1 : ((e₁.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₁.eval x).toDyadic.2.2 - q).toNat := by omega
                  have ha2 : ((e₂.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₂.eval x).toDyadic.2.2 - q).toNat := by omega
                  rw [ha1, ha2, Int.neg_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                  have h1i := Int.ofNat_le.mpr hu_lo
                  have h2i := Int.ofNat_le.mpr hv_hi
                  have hlt : I₂.hi * 2 ^ (eB - q).toNat < I₁.lo * 2 ^ (eB - q).toNat :=
                    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
                  have hlt_i := Int.ofNat_lt.mpr hlt
                  dsimp only [eB] at hlt_i
                  omega
                have hpos_mq : ((2 ^ (m - q).toNat : Nat) : Int) > 0 := by have := Nat.two_pow_pos (m - q).toNat; omega
                by_cases h : (((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                    -((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)) > 0
                · exact h
                · have hle0 : (((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                      -((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)) ≤ 0 := by omega
                  have := Int.mul_nonpos_of_nonpos_of_nonneg hle0 (by omega : (0 : Int) ≤ (2 ^ (m - q).toNat : Nat))
                  omega
              let sv : Int := ((e₁.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₁.eval x).toDyadic.2.2 - m).toNat : Nat) : Int) +
                  -((e₂.eval x).toDyadic.2.1 : Int) * ((2 ^ ((e₂.eval x).toDyadic.2.2 - m).toNat : Nat) : Int)
              change InScaled s (roundSigned fmt rm sv m) _
              unfold roundSigned
              have hne0 : (sv == 0) = false := beq_false_of_ne (by omega)
              have hnotlt : ¬(sv < 0) := by omega
              simp only [hne0, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hovf' : (I₁.hi - I₂.lo < 2 ^ (fmt.sigBits + 1) ∧ eB + (fmt.sigBits : Int) ≤ fmt.eMax) ∨
                  (I₁.hi - I₂.lo < 2 ^ (fmt.sigBits + 3) ∧ eB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax) := by
                rcases hovf with ⟨a, b⟩ | ⟨a, b⟩
                · exact Or.inl ⟨a, by omega⟩
                · exact Or.inr ⟨a, by omega⟩
              exact roundExact_scaled_interval (fmt := fmt) (n := sv.natAbs) (d := 1) (e := m)
                (lo := I₁.lo - I₂.hi) (hi := I₁.hi - I₂.lo) (eBase := eB) rm (by omega) (by omega)
                hulp4 (ulpMargin_sub (by omega)) (by omega) hovf'
                (by
                  rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                  simp only [Nat.mul_one]
                  apply Int.ofNat_le.mp
                  rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
                  dsimp only [sv]
                  rw [Int.add_mul, int_mul_two_pow_mul_two_pow, int_mul_two_pow_mul_two_pow]
                  have ha1 : ((e₁.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₁.eval x).toDyadic.2.2 - q).toNat := by omega
                  have ha2 : ((e₂.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₂.eval x).toDyadic.2.2 - q).toNat := by omega
                  rw [ha1, ha2, Int.neg_mul]
                  have hsub_i : (((I₁.lo - I₂.hi : Nat) : Int)) = (I₁.lo : Int) - (I₂.hi : Int) := by omega
                  rw [hsub_i, Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                  have h1i := Int.ofNat_le.mpr hu_lo
                  have h2i := Int.ofNat_le.mpr hv_hi
                  dsimp only [eB]
                  omega)
                (by
                  rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                  simp only [Nat.mul_one]
                  apply Int.ofNat_le.mp
                  rw [Int.natCast_mul, Int.natCast_mul, Int.natAbs_of_nonneg (by omega)]
                  dsimp only [sv]
                  rw [Int.add_mul, int_mul_two_pow_mul_two_pow, int_mul_two_pow_mul_two_pow]
                  have ha1 : ((e₁.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₁.eval x).toDyadic.2.2 - q).toNat := by omega
                  have ha2 : ((e₂.eval x).toDyadic.2.2 - m).toNat + (m - q).toNat = ((e₂.eval x).toDyadic.2.2 - q).toNat := by omega
                  rw [ha1, ha2, Int.neg_mul]
                  have hsub_i : (((I₁.hi - I₂.lo : Nat) : Int)) = (I₁.hi : Int) - (I₂.lo : Int) := by omega
                  rw [hsub_i, Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul]
                  have h1i := Int.ofNat_le.mpr hu_hi
                  have h2i := Int.ofNat_le.mpr hv_lo
                  dsimp only [eB]
                  omega)
            · simp at hI
          · simp at hI
        · simp at hI

/-! ### 6. Two Format-Polymorphic Top-Level Verification Theorems -/

/-- Exact point-domain checker for any `FPExpr fmt` over all positive normal floats (ideal for
    small minifloats like E3M4, E5M2 where `expBits + sigBits ≤ 10`). -/
def checkExactAt (e : FPExpr fmt) (lo hi : IEEEFloat fmt) (n : Nat) : Bool :=
  let x : IEEEFloat fmt := ⟨BitVec.ofNat _ n⟩
  if !x.sign && x.isNormal then
    let r := e.eval x
    fpLe lo r && fpLe r hi
  else true

theorem verify_posNormal_exact (e : FPExpr fmt) (lo hi : IEEEFloat fmt)
    (hok : checkPow2 (checkExactAt e lo hi) 0 (fmt.expBits + fmt.sigBits) = true)
    (x : IEEEFloat fmt) (hpos : x.sign = false) (hnorm : x.isNormal = true) :
    fpLe lo (e.eval x) = true ∧ fpLe (e.eval x) hi = true := by
  have hlt : x.bits.toNat < 2 ^ (fmt.expBits + fmt.sigBits) := by
    have hdec := bits_toNat_decomp x
    have hre := rawExp_lt x
    have hrs := rawSig_lt x
    simp only [hpos, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdec
    have h1 : (x.rawExp + 1) * 2 ^ fmt.sigBits ≤ 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
      Nat.mul_le_mul_right _ hre
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
    omega
  have h := checkPow2_sound (checkExactAt e lo hi) (fmt.expBits + fmt.sigBits) 0 hok x.bits.toNat (Nat.zero_le _) (by omega)
  have hx_eq : (⟨BitVec.ofNat fmt.totalBits x.bits.toNat⟩ : IEEEFloat fmt) = x := by
    cases x with | mk bx =>
    apply congrArg IEEEFloat.mk
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bx.isLt]
  unfold checkExactAt at h
  dsimp only at h
  rw [hx_eq, hpos, hnorm] at h
  simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.and_eq_true] at h
  exact h

/-- Symbolic-scale interval checker for ANY `FPExpr fmt` on interval `i ∈ [0, 2^depth)` of parity `p ∈ {0, 1}`. -/
def checkScaledAt (fmt : FloatFormat) (e : FPExpr fmt) (vLo vHi : Nat)
    (depth : Nat) (p : Nat) (i : Nat) : Bool :=
  let bHalf := (fmt.bias - 1) / 2
  let sMin : Int := if p == 0 then -(bHalf : Int) + 1 else -(bHalf : Int)
  let sMax : Int := if p == 0 then (((fmt.expMask - 1) / 2 : Nat) : Int) - (bHalf : Int)
                    else (((fmt.expMask - 2) / 2 : Nat) : Int) - (bHalf : Int)
  let step := 1 <<< (fmt.sigBits - depth)
  let mLo := i * step
  let mHi := mLo + step - 1
  match e.evalScaled fmt sMin sMax p mLo mHi with
  | some I => (I.k == 0) && (vLo ≤ I.lo) && (I.hi ≤ vHi)
  | none => false

/-- Hoists `floatToScaled fmt lo` and `floatToScaled fmt hi` outside the `2^depth` binary tree. -/
def checkScaledAll (fmt : FloatFormat) (e : FPExpr fmt) (lo hi : IEEEFloat fmt)
    (depth : Nat) (p : Nat) : Bool :=
  match floatToScaled fmt lo, floatToScaled fmt hi with
  | some vLo, some vHi => checkPow2 (checkScaledAt fmt e vLo vHi depth p) 0 depth
  | _, _ => false

/-- **Format-Polymorphic Symbolic-Scale Verification Theorem**:
    Proves `lo ≤ e.eval x ≤ hi` for EVERY positive normal `x : IEEEFloat fmt` (e.g. all $2.13 \times 10^9$
    FP32 inputs, or all FP16/BF16/FP64 inputs!) from two kernel-checked `checkScaledAll` calls! -/
theorem verify_posNormal_scaled (e : FPExpr fmt) (lo hi : IEEEFloat fmt) (depth : Nat)
    (hdepth : depth ≤ fmt.sigBits)
    (hbias_even : (fmt.bias - 1) % 2 = 0)
    (hlo_ok : lo.isFinite = true ∧ lo.sign = false ∧ lo.isZero = false)
    (hhi_ok : hi.isFinite = true ∧ hi.sign = false ∧ hi.isZero = false)
    (heven : checkScaledAll fmt e lo hi depth 0 = true)
    (hodd  : checkScaledAll fmt e lo hi depth 1 = true)
    (x : IEEEFloat fmt) (hpos : x.sign = false) (hnorm : x.isNormal = true) :
    fpLe lo (e.eval x) = true ∧ fpLe (e.eval x) hi = true := by
  have hE_bounds : 1 ≤ x.rawExp ∧ x.rawExp < fmt.expMask := by
    unfold IEEEFloat.isNormal at hnorm
    simp only [fp_simp, Bool.and_eq_true, bne_iff_ne] at hnorm
    have hlt := rawExp_lt x; rw [expMask_eq] at hnorm ⊢; omega
  have hM_lt : x.rawSig < 2 ^ fmt.sigBits := rawSig_lt x
  let bHalf := (fmt.bias - 1) / 2
  let p := x.rawExp % 2
  let sMin : Int := if p == 0 then -(bHalf : Int) + 1 else -(bHalf : Int)
  let sMax : Int := if p == 0 then (((fmt.expMask - 1) / 2 : Nat) : Int) - (bHalf : Int)
                    else (((fmt.expMask - 2) / 2 : Nat) : Int) - (bHalf : Int)
  let s : Int := ((x.rawExp / 2 : Nat) : Int) - (bHalf : Int)
  let step := 1 <<< (fmt.sigBits - depth)
  let i := x.rawSig / step
  have hstep_pos : step > 0 := by dsimp only [step]; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
  have hi_lt : i < 2 ^ depth := by
    dsimp only [i, step]
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show depth + (fmt.sigBits - depth) = fmt.sigBits by omega]
    exact hM_lt
  have hall : checkScaledAll fmt e lo hi depth p = true := by
    by_cases hp0 : p = 0
    · rw [hp0]; exact heven
    · have hp1 : p = 1 := by omega
      rw [hp1]; exact hodd
  unfold checkScaledAll at hall
  cases hflo : floatToScaled fmt lo with
  | none => simp [hflo] at hall
  | some vLo =>
    cases hfhi : floatToScaled fmt hi with
    | none => simp [hflo, hfhi] at hall
    | some vHi =>
      simp only [hflo, hfhi] at hall
      have hcheck := checkPow2_sound _ depth 0 hall i (Nat.zero_le _) (by omega)
      unfold checkScaledAt at hcheck
      change (match e.evalScaled fmt sMin sMax p (i * step) (i * step + step - 1) with
        | some I => I.k == 0 && decide (vLo ≤ I.lo) && decide (I.hi ≤ vHi)
        | none => false) = true at hcheck
      cases heval : e.evalScaled fmt sMin sMax p (i * step) (i * step + step - 1) with
      | none => simp [heval] at hcheck
      | some I =>
        simp only [heval, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
        rcases hcheck with ⟨⟨hk0, hvlo_le⟩, hvhi_le⟩
        have hm_lo : i * step ≤ x.rawSig := by
          dsimp only [i]; rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
        have hm_hi : x.rawSig ≤ i * step + step - 1 := by
          dsimp only [i]
          have hdm := Nat.div_add_mod x.rawSig step
          have hml := Nat.mod_lt x.rawSig hstep_pos
          rw [Nat.mul_comm] at hdm; omega
        have hs_lo : sMin ≤ s := by
          dsimp only [sMin, s, p, bHalf]
          split <;> rename_i hp0
          · have : x.rawExp % 2 = 0 := beq_iff_eq.mp hp0
            omega
          · omega
        have hs_hi : s ≤ sMax := by
          dsimp only [sMax, s, p, bHalf]
          split <;> rename_i hp0
          · omega
          · have : x.rawExp % 2 ≠ 0 := fun h => hp0 (beq_iff_eq.mpr h)
            omega
        have hIn := FPExpr.evalScaled_sound (fmt := fmt) (sMin := sMin) (sMax := sMax) (s := s)
          hs_lo hs_hi hpos hnorm (by omega) (by omega) hm_lo hm_hi hbias_even e I heval
        unfold InScaled at hIn
        rw [hk0] at hIn
        simp only [Int.zero_mul, Int.zero_sub] at hIn
        -- Extract exact values of `lo` and `hi` from `floatToScaled`
        have hval_of_f2s : ∀ (c : IEEEFloat fmt) (v : Nat), floatToScaled fmt c = some v →
            PosRatEq v 1 (-((fmt.sigBits + 1 : Nat) : Int)) c.toDyadic.2.1 1 c.toDyadic.2.2 := by
          intro c v h
          unfold floatToScaled at h
          split at h
          · dsimp only at h
            split at h
            · rename_i hsh
              simp only [Option.some.injEq] at h; subst h
              have hsh' : c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int) ≥ 0 := hsh
              rw [posRatEq_iff_common _ _ _ _ _ _ (-((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
              simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.shiftLeft_eq]
              have hexp : (c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int)).toNat = (c.toDyadic.2.2 - -((fmt.sigBits + 1 : Nat) : Int)).toNat := by omega
              rw [hexp]
            · simp at h
          · simp at h
        have hlo_eq := hval_of_f2s lo vLo hflo
        have hhi_eq := hval_of_f2s hi vHi hfhi
        have hlo_nan : lo.isNaN = false := by
          have := isFinite_iff_not_nan_and_not_inf lo; rw [hlo_ok.1] at this
          cases h : lo.isNaN
          · rfl
          · rw [h] at this; simp at this
        have hhi_nan : hi.isNaN = false := by
          have := isFinite_iff_not_nan_and_not_inf hi; rw [hhi_ok.1] at this
          cases h : hi.isNaN
          · rfl
          · rw [h] at this; simp at this
        have hr_nan : (e.eval x).isNaN = false := by
          have := isFinite_iff_not_nan_and_not_inf (e.eval x); rw [hIn.1] at this
          cases h : (e.eval x).isNaN
          · rfl
          · rw [h] at this; simp at this
        let P : Int := ((fmt.sigBits + 1 : Nat) : Int)
        constructor
        · unfold fpLe
          simp only [hlo_nan, hr_nan, Bool.not_false, Bool.true_and]
          rw [compareNonNaN_same_sign_ne_gt (by rw [hlo_ok.2.1, hIn.2.1])]
          right; simp only [hlo_ok.2.1, Bool.false_eq_true, ↓reduceIte]
          rw [← posRatLe_toDyadic_iff hlo_ok.1 hlo_ok.2.2 hIn.1 hIn.2.2.1]
          have hlo_le : PosRatLe lo.toDyadic.2.1 1 lo.toDyadic.2.2 I.lo 1 (-P) := by
            let q := min (-P) lo.toDyadic.2.2
            have heq := (posRatEq_iff_common _ _ _ _ _ _ q (by omega) (by omega)).mp hlo_eq
            rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
            simp only [Nat.mul_one] at heq ⊢
            rw [← heq]; exact Nat.mul_le_mul_right _ hvlo_le
          exact posRatLe_trans (by omega) (by omega) (by omega) hlo_le hIn.2.2.2.1
        · unfold fpLe
          simp only [hhi_nan, hr_nan, Bool.not_false, Bool.true_and]
          rw [compareNonNaN_same_sign_ne_gt (by rw [hIn.2.1, hhi_ok.2.1])]
          right; simp only [hIn.2.1, Bool.false_eq_true, ↓reduceIte]
          rw [← posRatLe_toDyadic_iff hIn.1 hIn.2.2.1 hhi_ok.1 hhi_ok.2.2]
          have hhi_le : PosRatLe I.hi 1 (-P) hi.toDyadic.2.1 1 hi.toDyadic.2.2 := by
            let q := min (-P) hi.toDyadic.2.2
            have heq := (posRatEq_iff_common _ _ _ _ _ _ q (by omega) (by omega)).mp hhi_eq
            rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
            simp only [Nat.mul_one] at heq ⊢
            rw [← heq]; exact Nat.mul_le_mul_right _ hvhi_le
          exact posRatLe_trans (by omega) (by omega) (by omega) hIn.2.2.2.2 hhi_le

/-! ### 6b. Pure-`Nat` Compiled Evaluator (`NatExpr`) & Adaptive Bisection (`checkAdaptive`)

To achieve ~100× faster kernel `decide` (pure GMP `Nat.add`/`Nat.sub`/`Nat.mul`/`Nat.div`/`Nat.ble`
with zero `Int`, zero `BitVec`, zero `<<<` inside the interval loop, plus automatic `e * e → sq e`
sharing and adaptive branch-and-bound bisection), we compile `FPExpr fmt` ONCE into `NatExpr`
before running `checkAdaptive`, and prove `compileNat_sound` back to `FPExpr.evalScaled`. -/

/-- Adaptive branch-and-bound bisection over `[lo, lo + width)`.
    Stops as soon as `f lo (lo + width - 1)` succeeds, bisecting only intervals near the boundary! -/
def checkAdaptive (f : Nat → Nat → Bool) (lo width : Nat) : Nat → Bool
  | 0 => f lo (lo + width - 1)
  | fuel + 1 =>
    if f lo (lo + width - 1) then true
    else
      let half := width / 2
      checkAdaptive f lo half fuel && checkAdaptive f (lo + half) (width - half) fuel

theorem checkAdaptive_sound (f : Nat → Nat → Bool) :
    ∀ (fuel lo width : Nat), width > 0 → checkAdaptive f lo width fuel = true →
      ∀ n, lo ≤ n → n < lo + width → ∃ a b, a ≤ n ∧ n ≤ b ∧ f a b = true
  | 0, lo, width, hw, h, n, hlo, hhi =>
    ⟨lo, lo + width - 1, hlo, by omega, h⟩
  | fuel + 1, lo, width, hw, h, n, hlo, hhi => by
    unfold checkAdaptive at h
    split at h
    · rename_i hok
      exact ⟨lo, lo + width - 1, hlo, by omega, hok⟩
    · rename_i _
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
      by_cases hlt : n < lo + width / 2
      · exact checkAdaptive_sound f fuel lo (width / 2) (by omega) h1 n hlo hlt
      · exact checkAdaptive_sound f fuel (lo + width / 2) (width - width / 2) (by omega) h2 n (by omega) (by omega)

/-- Pure-`Nat` compiled interval AST: all `Int` scale exponents, `ulpMargin`, overflow bounds,
    and `BitVec` constants are precomputed ONCE before bisection. -/
inductive NatExpr where
  | var (isOdd : Bool) (twoSig : Nat)
  | const (v : Nat)
  | abs (e : NatExpr)
  | bitSubShift1 (c baseE p twoSig yLoMin yHiMax : Nat)
  | mul (twoP ulp hiLimit : Nat) (e₁ e₂ : NatExpr)
  | sq (twoP ulp hiLimit : Nat) (e : NatExpr)
  | add (ulp hiLimit : Nat) (e₁ e₂ : NatExpr)
  | sub (ulp hiLimit : Nat) (e₁ e₂ : NatExpr)
  deriving DecidableEq

/-- Pure-`Nat` runtime evaluator (zero `Int`, zero `BitVec`, zero `<<<`). -/
def NatExpr.eval (mLo mHi : Nat) : NatExpr → Option (Nat × Nat)
  | .var isOdd twoSig =>
    if isOdd then some (2 * (twoSig + mLo), 2 * (twoSig + mHi))
    else some (twoSig + mLo, twoSig + mHi)
  | .const v => some (v, v)
  | .abs e => e.eval mLo mHi
  | .bitSubShift1 c baseE p twoSig yLoMin yHiMax =>
    let yBitsHi := c - ((baseE + p) * twoSig + mLo) / 2
    let yBitsLo := c - ((baseE + p) * twoSig + mHi) / 2
    let yLoE := yBitsLo / twoSig
    let yHiE := yBitsHi / twoSig
    if Nat.ble ((baseE + p) * twoSig + mHi) (2 * c) &&
       Nat.ble yLoMin yLoE && Nat.ble yHiE yHiMax then
      let loM := twoSig + yBitsLo % twoSig
      let hiM := twoSig + yBitsHi % twoSig
      let lo := if Nat.ble yLoE baseE then loM else 2 * loM
      let hi := if Nat.ble yHiE baseE then hiM else 2 * hiM
      some (lo, hi)
    else none
  | .mul twoP ulp hiLimit e₁ e₂ =>
    match e₁.eval mLo mHi, e₂.eval mLo mHi with
    | some (lo₁, hi₁), some (lo₂, hi₂) =>
      let lo := (lo₁ * lo₂) / twoP
      let hi := (hi₁ * hi₂ + twoP - 1) / twoP
      if Nat.ble ulp lo && Nat.ble (hi + 1) hiLimit then some (lo - ulp, hi + ulp) else none
    | _, _ => none
  | .sq twoP ulp hiLimit e =>
    match e.eval mLo mHi with
    | some (lo₁, hi₁) =>
      let lo := (lo₁ * lo₁) / twoP
      let hi := (hi₁ * hi₁ + twoP - 1) / twoP
      if Nat.ble ulp lo && Nat.ble (hi + 1) hiLimit then some (lo - ulp, hi + ulp) else none
    | none => none
  | .add ulp hiLimit e₁ e₂ =>
    match e₁.eval mLo mHi, e₂.eval mLo mHi with
    | some (lo₁, hi₁), some (lo₂, hi₂) =>
      let lo := lo₁ + lo₂
      let hi := hi₁ + hi₂
      if Nat.ble ulp lo && Nat.ble (hi + 1) hiLimit then some (lo - ulp, hi + ulp) else none
    | _, _ => none
  | .sub ulp hiLimit e₁ e₂ =>
    match e₁.eval mLo mHi, e₂.eval mLo mHi with
    | some (lo₁, hi₁), some (lo₂, hi₂) =>
      if Nat.ble (hi₂ + ulp) lo₁ && Nat.ble lo₂ hi₁ then
        let lo := lo₁ - hi₂
        let hi := hi₁ - lo₂
        if Nat.ble (hi + 1) hiLimit then some (lo - ulp, hi + ulp) else none
      else none
    | _, _ => none

/-- Precompute the static upper bound `hiLimit` on `hi` (i.e. `hi < hiLimit` implies `okOvf`). -/
def staticHiLimit (fmt : FloatFormat) (eMaxB : Int) : Nat :=
  if eMaxB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax then 2 ^ (fmt.sigBits + 3)
  else if eMaxB + (fmt.sigBits : Int) ≤ fmt.eMax then 2 ^ (fmt.sigBits + 1)
  else 0

/-- Compile `FPExpr fmt` ONCE into a pure-`Nat` `NatExpr` plus its static exponent-scale `k`. -/
def compileNat (fmt : FloatFormat) (sMin sMax : Int) (p : Nat) : FPExpr fmt → Option (NatExpr × Int)
  | .var => some (.var (p != 0) (2 ^ fmt.sigBits), 2)
  | .const c =>
    match floatToScaled fmt c with
    | some v => some (.const v, 0)
    | none => none
  | .abs e =>
    match compileNat fmt sMin sMax p e with
    | some (ne, k) => some (.abs ne, k)
    | none => none
  | .bitSubShift1 c .var =>
    let baseE := fmt.bias - 1
    let twoSig := 2 ^ fmt.sigBits
    let yLoMin := max baseE (1 + sMax).toNat
    let yHiMax := min fmt.bias ((fmt.expMask : Int) + sMin - 1).toNat
    if (fmt.expMask * twoSig) / 2 ≤ c && c < 2 ^ (fmt.expBits + fmt.sigBits) &&
       (fmt.expMask : Int) + sMin ≥ 1 then
      some (.bitSubShift1 c baseE p twoSig yLoMin yHiMax, -1)
    else none
  | .bitSubShift1 _ _ => none
  | .mul _ e₁ e₂ =>
    match compileNat fmt sMin sMax p e₁, compileNat fmt sMin sMax p e₂ with
    | some (ne₁, k₁), some (ne₂, k₂) =>
      let k := k₁ + k₂
      let P := fmt.sigBits + 1
      let eMinB := linMin k sMin sMax - (P : Int)
      let eMaxB := linMax k sMin sMax - (P : Int)
      let ulp := ulpMargin fmt eMinB
      let hiLimit := staticHiLimit fmt eMaxB
      if ne₁ = ne₂ then some (.sq (2 ^ P) ulp hiLimit ne₁, k)
      else some (.mul (2 ^ P) ulp hiLimit ne₁ ne₂, k)
    | _, _ => none
  | .add _ e₁ e₂ =>
    match compileNat fmt sMin sMax p e₁, compileNat fmt sMin sMax p e₂ with
    | some (ne₁, k₁), some (ne₂, k₂) =>
      if k₁ == k₂ then
        let P := fmt.sigBits + 1
        let eMinB := linMin k₁ sMin sMax - (P : Int)
        let eMaxB := linMax k₁ sMin sMax - (P : Int)
        let ulp := ulpMargin fmt eMinB
        let hiLimit := staticHiLimit fmt eMaxB
        some (.add ulp hiLimit ne₁ ne₂, k₁)
      else none
    | _, _ => none
  | .sub _ e₁ e₂ =>
    match compileNat fmt sMin sMax p e₁, compileNat fmt sMin sMax p e₂ with
    | some (ne₁, k₁), some (ne₂, k₂) =>
      if k₁ == k₂ then
        let P := fmt.sigBits + 1
        let eMinB := linMin k₁ sMin sMax - (P : Int)
        let eMaxB := linMax k₁ sMin sMax - (P : Int)
        let ulp := ulpMargin fmt eMinB
        let hiLimit := staticHiLimit fmt eMaxB
        some (.sub ulp hiLimit ne₁ ne₂, k₁)
      else none
    | _, _ => none

omit hv in
private theorem staticHiLimit_sound (fmt : FloatFormat) (eMaxB : Int) (hi : Nat)
    (h : Nat.ble (hi + 1) (staticHiLimit fmt eMaxB) = true) :
    ((decide (hi < 1 <<< (fmt.sigBits + 1)) && decide (eMaxB + (fmt.sigBits : Int) ≤ fmt.eMax)) ||
     (decide (hi < 1 <<< (fmt.sigBits + 3)) && decide (eMaxB + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax))) = true := by
  have hlt : hi < staticHiLimit fmt eMaxB := by
    have := Nat.le_of_ble_eq_true h; omega
  unfold staticHiLimit at hlt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul]
  split at hlt
  · rename_i h3; exact Or.inr ⟨hlt, h3⟩
  · split at hlt
    · rename_i h1; exact Or.inl ⟨hlt, h1⟩
    · omega

omit hv in
theorem compileNat_sound (fmt : FloatFormat) (sMin sMax : Int) (p mLo mHi : Nat) (hm : mLo ≤ mHi) :
    ∀ (e : FPExpr fmt) (ne : NatExpr) (k : Int) (lo hi : Nat),
      compileNat fmt sMin sMax p e = some (ne, k) →
      ne.eval mLo mHi = some (lo, hi) →
      e.evalScaled fmt sMin sMax p mLo mHi = some ⟨lo, hi, k⟩ := by
  intro e
  induction e with
  | var =>
    intro ne k lo hi hc he
    simp only [compileNat, Option.some.injEq, Prod.mk.injEq] at hc
    rcases hc with ⟨rfl, rfl⟩
    simp only [NatExpr.eval, FPExpr.evalScaled, Nat.shiftLeft_eq, Nat.one_mul] at he ⊢
    cases hp : (p == 0)
    · have hb : (p != 0) = true := by simp [bne, hp]
      simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
    · have hb : (p != 0) = false := by simp [bne, hp]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      simp only [hp, ↓reduceIte]
  | const c =>
    intro ne k lo hi hc he
    simp only [compileNat] at hc
    cases hfc : floatToScaled fmt c with
    | none => simp [hfc] at hc
    | some v =>
      simp only [hfc, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [NatExpr.eval, Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      simp only [FPExpr.evalScaled, hfc]
  | abs e ih =>
    intro ne k lo hi hc he
    simp only [compileNat] at hc
    cases h1 : compileNat fmt sMin sMax p e with
    | none => simp [h1] at hc
    | some pair =>
      rcases pair with ⟨ne₁, k₁⟩
      simp only [h1, Option.some.injEq, Prod.mk.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      simp only [NatExpr.eval] at he
      exact ih ne₁ k₁ lo hi h1 he
  | bitSubShift1 c e _ =>
    intro ne k lo hi hc he
    cases e with
    | var =>
      simp only [compileNat] at hc
      split at hc
      · rename_i hstatic
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        rcases hc with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hstatic
        rcases hstatic with ⟨⟨hs1, hs2⟩, hs3⟩
        simp only [NatExpr.eval] at he
        split at he
        · rename_i hdyn
          simp only [Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true] at hdyn
          rcases hdyn with ⟨⟨hd1, hd2⟩, hd3⟩
          have hd1' := Nat.le_of_ble_eq_true hd1
          have hd2' := Nat.le_of_ble_eq_true hd2
          have hd3' := Nat.le_of_ble_eq_true hd3
          simp only [FPExpr.evalScaled, Nat.shiftLeft_eq, Nat.one_mul]
          have hcond :
              (decide ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi ≤ 2 * c) &&
               decide (fmt.expMask * 2 ^ fmt.sigBits / 2 ≤ c) &&
               decide (c < 2 ^ (fmt.expBits + fmt.sigBits)) &&
               decide (fmt.bias - 1 ≤ (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits) &&
               decide ((c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits ≤ fmt.bias) &&
               decide ((((c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits : Nat) : Int) - sMax ≥ 1) &&
               decide ((((c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits : Nat) : Int) - sMin < (fmt.expMask : Int))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨⟨⟨⟨hd1', hs1⟩, hs2⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩
          rw [if_pos hcond]
          have hle_bits : c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2 ≤ c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2 := by
            have := Nat.div_le_div_right (c := 2) (show (fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo ≤ (fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi by omega)
            omega
          have hle_exp := Nat.div_le_div_right (c := 2 ^ fmt.sigBits) hle_bits
          congr 1; congr 1
          · unfold bitsToFp; simp only [Nat.shiftLeft_eq, Nat.one_mul]
            have hge : fmt.bias - 1 ≤ (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits := by omega
            have hle : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits ≤ fmt.bias := by omega
            rw [if_pos hge]
            split
            · rename_i hble
              have heq := Nat.le_of_ble_eq_true hble
              have : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits - (fmt.bias - 1) = 0 := by omega
              rw [this, Nat.pow_zero, Nat.mul_one]
            · rename_i hble
              have hgt : ¬((c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits ≤ fmt.bias - 1) :=
                fun h => hble (Nat.ble_eq_true_of_le h)
              have : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mHi) / 2) / 2 ^ fmt.sigBits - (fmt.bias - 1) = 1 := by omega
              rw [this, Nat.pow_one, Nat.mul_comm]
          · unfold bitsToFp; simp only [Nat.shiftLeft_eq, Nat.one_mul]
            have hle : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits ≤ fmt.bias := by omega
            have hge : fmt.bias - 1 ≤ (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits := by omega
            rw [if_pos hge]
            split
            · rename_i hble
              have heq := Nat.le_of_ble_eq_true hble
              have : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits - (fmt.bias - 1) = 0 := by omega
              rw [this, Nat.pow_zero, Nat.mul_one]
            · rename_i hble
              have hgt : ¬((c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits ≤ fmt.bias - 1) :=
                fun h => hble (Nat.ble_eq_true_of_le h)
              have : (c - ((fmt.bias - 1 + p) * 2 ^ fmt.sigBits + mLo) / 2) / 2 ^ fmt.sigBits - (fmt.bias - 1) = 1 := by omega
              rw [this, Nat.pow_one, Nat.mul_comm]
        · simp at he
      · simp at hc
    | const _ | abs _ | add _ _ _ | sub _ _ _ | mul _ _ _ | bitSubShift1 _ _ =>
      simp [compileNat] at hc
  | mul rm e₁ e₂ ih₁ ih₂ =>
    intro ne k lo hi hc he
    simp only [compileNat] at hc
    cases h1 : compileNat fmt sMin sMax p e₁ with
    | none => simp [h1] at hc
    | some p1 =>
      rcases p1 with ⟨ne₁, k₁⟩
      cases h2 : compileNat fmt sMin sMax p e₂ with
      | none => simp [h1, h2] at hc
      | some p2 =>
        rcases p2 with ⟨ne₂, k₂⟩
        simp only [h1, h2] at hc
        split at hc
        · rename_i heq_ne
          subst heq_ne
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [NatExpr.eval] at he
          cases he1 : ne₁.eval mLo mHi with
          | none => simp [he1] at he
          | some r1 =>
            rcases r1 with ⟨lo₁, hi₁⟩
            simp only [he1] at he
            split at he
            · rename_i hok
              simp only [Option.some.injEq, Prod.mk.injEq] at he
              rcases he with ⟨rfl, rfl⟩
              simp only [Bool.and_eq_true] at hok
              have hlo_ulp := Nat.le_of_ble_eq_true hok.1
              have hovf := staticHiLimit_sound fmt _ _ hok.2
              have hes1 := ih₁ ne₁ k₁ lo₁ hi₁ h1 he1
              have hes2 := ih₂ ne₁ k₂ lo₁ hi₁ h2 he1
              simp only [FPExpr.evalScaled, hes1, hes2, Nat.shiftLeft_eq, Nat.one_mul]
              have hcond : (decide (ulpMargin fmt (linMin (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int)) ≤
                  lo₁ * lo₁ / 2 ^ (fmt.sigBits + 1)) &&
                  ((decide ((hi₁ * hi₁ + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 1)) &&
                    decide (linMax (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + (fmt.sigBits : Int) ≤ fmt.eMax)) ||
                   (decide ((hi₁ * hi₁ + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 3)) &&
                    decide (linMax (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)))) = true := by
                simp only [Nat.shiftLeft_eq, Nat.one_mul] at hovf
                simp only [Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hlo_ulp, hovf⟩
              rw [if_pos hcond]
            · simp at he
        · simp only [Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [NatExpr.eval] at he
          cases he1 : ne₁.eval mLo mHi with
          | none => simp [he1] at he
          | some r1 =>
            rcases r1 with ⟨lo₁, hi₁⟩
            cases he2 : ne₂.eval mLo mHi with
            | none => simp [he1, he2] at he
            | some r2 =>
              rcases r2 with ⟨lo₂, hi₂⟩
              simp only [he1, he2] at he
              split at he
              · rename_i hok
                simp only [Option.some.injEq, Prod.mk.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true] at hok
                have hlo_ulp := Nat.le_of_ble_eq_true hok.1
                have hovf := staticHiLimit_sound fmt _ _ hok.2
                have hes1 := ih₁ ne₁ k₁ lo₁ hi₁ h1 he1
                have hes2 := ih₂ ne₂ k₂ lo₂ hi₂ h2 he2
                simp only [FPExpr.evalScaled, hes1, hes2, Nat.shiftLeft_eq, Nat.one_mul]
                have hcond : (decide (ulpMargin fmt (linMin (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int)) ≤
                    lo₁ * lo₂ / 2 ^ (fmt.sigBits + 1)) &&
                    ((decide ((hi₁ * hi₂ + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 1)) &&
                      decide (linMax (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + (fmt.sigBits : Int) ≤ fmt.eMax)) ||
                     (decide ((hi₁ * hi₂ + 2 ^ (fmt.sigBits + 1) - 1) / 2 ^ (fmt.sigBits + 1) < 2 ^ (fmt.sigBits + 3)) &&
                      decide (linMax (k₁ + k₂) sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)))) = true := by
                  simp only [Nat.shiftLeft_eq, Nat.one_mul] at hovf
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hlo_ulp, hovf⟩
                rw [if_pos hcond]
              · simp at he
  | add rm e₁ e₂ ih₁ ih₂ =>
    intro ne k lo hi hc he
    simp only [compileNat] at hc
    cases h1 : compileNat fmt sMin sMax p e₁ with
    | none => simp [h1] at hc
    | some p1 =>
      rcases p1 with ⟨ne₁, k₁⟩
      cases h2 : compileNat fmt sMin sMax p e₂ with
      | none => simp [h1, h2] at hc
      | some p2 =>
        rcases p2 with ⟨ne₂, k₂⟩
        simp only [h1, h2] at hc
        split at hc
        · rename_i hk
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [NatExpr.eval] at he
          cases he1 : ne₁.eval mLo mHi with
          | none => simp [he1] at he
          | some r1 =>
            rcases r1 with ⟨lo₁, hi₁⟩
            cases he2 : ne₂.eval mLo mHi with
            | none => simp [he1, he2] at he
            | some r2 =>
              rcases r2 with ⟨lo₂, hi₂⟩
              simp only [he1, he2] at he
              split at he
              · rename_i hok
                simp only [Option.some.injEq, Prod.mk.injEq] at he
                rcases he with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true] at hok
                have hlo_ulp := Nat.le_of_ble_eq_true hok.1
                have hovf := staticHiLimit_sound fmt _ _ hok.2
                have hes1 := ih₁ ne₁ k₁ lo₁ hi₁ h1 he1
                have hes2 := ih₂ ne₂ k₂ lo₂ hi₂ h2 he2
                simp only [FPExpr.evalScaled, hes1, hes2, hk, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
                have hcond : (decide (ulpMargin fmt (linMin k₁ sMin sMax - ((fmt.sigBits + 1 : Nat) : Int)) ≤ lo₁ + lo₂) &&
                    ((decide (hi₁ + hi₂ < 2 ^ (fmt.sigBits + 1)) &&
                      decide (linMax k₁ sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + (fmt.sigBits : Int) ≤ fmt.eMax)) ||
                     (decide (hi₁ + hi₂ < 2 ^ (fmt.sigBits + 3)) &&
                      decide (linMax k₁ sMin sMax - ((fmt.sigBits + 1 : Nat) : Int) + ((fmt.sigBits + 3 : Nat) : Int) ≤ fmt.eMax)))) = true := by
                  simp only [Nat.shiftLeft_eq, Nat.one_mul] at hovf
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hlo_ulp, hovf⟩
                rw [if_pos hcond]
              · simp at he
        · simp at hc
  | sub rm e₁ e₂ ih₁ ih₂ =>
    intro ne k lo hi hc he
    simp only [compileNat] at hc
    cases h1 : compileNat fmt sMin sMax p e₁ with
    | none => simp [h1] at hc
    | some p1 =>
      rcases p1 with ⟨ne₁, k₁⟩
      cases h2 : compileNat fmt sMin sMax p e₂ with
      | none => simp [h1, h2] at hc
      | some p2 =>
        rcases p2 with ⟨ne₂, k₂⟩
        simp only [h1, h2] at hc
        split at hc
        · rename_i hk
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [NatExpr.eval] at he
          cases he1 : ne₁.eval mLo mHi with
          | none => simp [he1] at he
          | some r1 =>
            rcases r1 with ⟨lo₁, hi₁⟩
            cases he2 : ne₂.eval mLo mHi with
            | none => simp [he1, he2] at he
            | some r2 =>
              rcases r2 with ⟨lo₂, hi₂⟩
              simp only [he1, he2] at he
              split at he
              · rename_i hsub
                split at he
                · rename_i hok
                  simp only [Option.some.injEq, Prod.mk.injEq] at he
                  rcases he with ⟨rfl, rfl⟩
                  simp only [Bool.and_eq_true] at hsub
                  have hs1 := Nat.le_of_ble_eq_true hsub.1
                  have hs2 := Nat.le_of_ble_eq_true hsub.2
                  have hovf := staticHiLimit_sound fmt _ _ hok
                  have hes1 := ih₁ ne₁ k₁ lo₁ hi₁ h1 he1
                  have hes2 := ih₂ ne₂ k₂ lo₂ hi₂ h2 he2
                  simp only [FPExpr.evalScaled, hes1, hes2, hk, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
                  have hsub_cond : (decide (hi₂ + ulpMargin fmt (linMin k₁ sMin sMax - ((fmt.sigBits + 1 : Nat) : Int)) ≤ lo₁) &&
                      decide (lo₂ ≤ hi₁)) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hs1, hs2⟩
                  rw [if_pos hsub_cond]
                  simp only [Nat.shiftLeft_eq, Nat.one_mul] at hovf
                  rw [if_pos hovf]
                · simp at he
              · simp at he
        · simp at hc

/-- Compiled pure-`Nat` adaptive checker: compiles `e` ONCE and runs `checkAdaptive` on `NatExpr`! -/
def checkCompiledAll (fmt : FloatFormat) (e : FPExpr fmt) (lo hi : IEEEFloat fmt)
    (fuel : Nat) (p : Nat) : Bool :=
  let bHalf := (fmt.bias - 1) / 2
  let sMin : Int := if p == 0 then -(bHalf : Int) + 1 else -(bHalf : Int)
  let sMax : Int := if p == 0 then (((fmt.expMask - 1) / 2 : Nat) : Int) - (bHalf : Int)
                    else (((fmt.expMask - 2) / 2 : Nat) : Int) - (bHalf : Int)
  match compileNat fmt sMin sMax p e, floatToScaled fmt lo, floatToScaled fmt hi with
  | some (ne, k), some vLo, some vHi =>
    if k == 0 then
      checkAdaptive (fun mLo mHi =>
        match ne.eval mLo mHi with
        | some (rLo, rHi) => Nat.ble vLo rLo && Nat.ble rHi vHi
        | none => false) 0 (2 ^ fmt.sigBits) fuel
    else false
  | _, _, _ => false

/-- **Fast Format-Polymorphic Compiled + Adaptive Verification Theorem**:
    Proves `lo ≤ e.eval x ≤ hi` for EVERY positive normal `x : IEEEFloat fmt` via two
    pure-`Nat` compiled adaptive-bisection checks (`checkCompiledAll`). -/
theorem verify_posNormal_compiled (e : FPExpr fmt) (lo hi : IEEEFloat fmt) (fuel : Nat)
    (hbias_even : (fmt.bias - 1) % 2 = 0)
    (hlo_ok : lo.isFinite = true ∧ lo.sign = false ∧ lo.isZero = false)
    (hhi_ok : hi.isFinite = true ∧ hi.sign = false ∧ hi.isZero = false)
    (heven : checkCompiledAll fmt e lo hi fuel 0 = true)
    (hodd  : checkCompiledAll fmt e lo hi fuel 1 = true)
    (x : IEEEFloat fmt) (hpos : x.sign = false) (hnorm : x.isNormal = true) :
    fpLe lo (e.eval x) = true ∧ fpLe (e.eval x) hi = true := by
  have hE_bounds : 1 ≤ x.rawExp ∧ x.rawExp < fmt.expMask := by
    unfold IEEEFloat.isNormal at hnorm
    simp only [fp_simp, Bool.and_eq_true, bne_iff_ne] at hnorm
    have hlt := rawExp_lt x; rw [expMask_eq] at hnorm ⊢; omega
  have hM_lt : x.rawSig < 2 ^ fmt.sigBits := rawSig_lt x
  let bHalf := (fmt.bias - 1) / 2
  let p := x.rawExp % 2
  let sMin : Int := if p == 0 then -(bHalf : Int) + 1 else -(bHalf : Int)
  let sMax : Int := if p == 0 then (((fmt.expMask - 1) / 2 : Nat) : Int) - (bHalf : Int)
                    else (((fmt.expMask - 2) / 2 : Nat) : Int) - (bHalf : Int)
  let s : Int := ((x.rawExp / 2 : Nat) : Int) - (bHalf : Int)
  have hall : checkCompiledAll fmt e lo hi fuel p = true := by
    by_cases hp0 : p = 0
    · rw [hp0]; exact heven
    · have hp1 : p = 1 := by omega
      rw [hp1]; exact hodd
  unfold checkCompiledAll at hall
  change (match compileNat fmt sMin sMax p e, floatToScaled fmt lo, floatToScaled fmt hi with
    | some (ne, k), some vLo, some vHi =>
      if k == 0 then
        checkAdaptive (fun mLo mHi =>
          match ne.eval mLo mHi with
          | some (rLo, rHi) => Nat.ble vLo rLo && Nat.ble rHi vHi
          | none => false) 0 (2 ^ fmt.sigBits) fuel
      else false
    | _, _, _ => false) = true at hall
  cases hcomp : compileNat fmt sMin sMax p e with
  | none => simp [hcomp] at hall
  | some pair =>
    rcases pair with ⟨ne, k⟩
    cases hflo : floatToScaled fmt lo with
    | none => simp [hcomp, hflo] at hall
    | some vLo =>
      cases hfhi : floatToScaled fmt hi with
      | none => simp [hcomp, hflo, hfhi] at hall
      | some vHi =>
        simp only [hcomp, hflo, hfhi] at hall
        split at hall
        · rename_i hk0_b
          have hk0 : k = 0 := beq_iff_eq.mp hk0_b
          have ⟨mLo, mHi, hm_lo, hm_hi, hpt⟩ :=
            checkAdaptive_sound _ fuel 0 (2 ^ fmt.sigBits) (Nat.two_pow_pos _) hall x.rawSig (Nat.zero_le _) (by omega)
          cases hne : ne.eval mLo mHi with
          | none => simp [hne] at hpt
          | some rpair =>
            rcases rpair with ⟨rLo, rHi⟩
            simp only [hne, Bool.and_eq_true] at hpt
            have hvlo_le := Nat.le_of_ble_eq_true hpt.1
            have hvhi_le := Nat.le_of_ble_eq_true hpt.2
            have heval := compileNat_sound fmt sMin sMax p mLo mHi (by omega) e ne k rLo rHi hcomp hne
            have hs_lo : sMin ≤ s := by
              dsimp only [sMin, s, p, bHalf]
              split <;> rename_i hp0
              · have : x.rawExp % 2 = 0 := beq_iff_eq.mp hp0; omega
              · omega
            have hs_hi : s ≤ sMax := by
              dsimp only [sMax, s, p, bHalf]
              split <;> rename_i hp0
              · omega
              · have : x.rawExp % 2 ≠ 0 := fun h => hp0 (beq_iff_eq.mpr h); omega
            have hIn := FPExpr.evalScaled_sound (fmt := fmt) (sMin := sMin) (sMax := sMax) (s := s)
              hs_lo hs_hi hpos hnorm (by omega) (by omega) hm_lo hm_hi hbias_even e ⟨rLo, rHi, k⟩ heval
            unfold InScaled at hIn
            rw [hk0] at hIn
            simp only [Int.zero_mul, Int.zero_sub] at hIn
            have hval_of_f2s : ∀ (c : IEEEFloat fmt) (v : Nat), floatToScaled fmt c = some v →
                PosRatEq v 1 (-((fmt.sigBits + 1 : Nat) : Int)) c.toDyadic.2.1 1 c.toDyadic.2.2 := by
              intro c v h
              unfold floatToScaled at h
              split at h
              · dsimp only at h
                split at h
                · rename_i hsh
                  simp only [Option.some.injEq] at h; subst h
                  have hsh' : c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int) ≥ 0 := hsh
                  rw [posRatEq_iff_common _ _ _ _ _ _ (-((fmt.sigBits + 1 : Nat) : Int)) (Int.le_refl _) (by omega)]
                  simp only [Nat.mul_one, Int.sub_self, Int.toNat_zero, Nat.pow_zero, Nat.shiftLeft_eq]
                  have hexp : (c.toDyadic.2.2 + ((fmt.sigBits + 1 : Nat) : Int)).toNat = (c.toDyadic.2.2 - -((fmt.sigBits + 1 : Nat) : Int)).toNat := by omega
                  rw [hexp]
                · simp at h
              · simp at h
            have hlo_eq := hval_of_f2s lo vLo hflo
            have hhi_eq := hval_of_f2s hi vHi hfhi
            have hlo_nan : lo.isNaN = false := by
              have := isFinite_iff_not_nan_and_not_inf lo; rw [hlo_ok.1] at this
              cases h : lo.isNaN; · rfl
              · rw [h] at this; simp at this
            have hhi_nan : hi.isNaN = false := by
              have := isFinite_iff_not_nan_and_not_inf hi; rw [hhi_ok.1] at this
              cases h : hi.isNaN; · rfl
              · rw [h] at this; simp at this
            have hr_nan : (e.eval x).isNaN = false := by
              have := isFinite_iff_not_nan_and_not_inf (e.eval x); rw [hIn.1] at this
              cases h : (e.eval x).isNaN; · rfl
              · rw [h] at this; simp at this
            let P : Int := ((fmt.sigBits + 1 : Nat) : Int)
            constructor
            · unfold fpLe
              simp only [hlo_nan, hr_nan, Bool.not_false, Bool.true_and]
              rw [compareNonNaN_same_sign_ne_gt (by rw [hlo_ok.2.1, hIn.2.1])]
              right; simp only [hlo_ok.2.1, Bool.false_eq_true, ↓reduceIte]
              rw [← posRatLe_toDyadic_iff hlo_ok.1 hlo_ok.2.2 hIn.1 hIn.2.2.1]
              have hlo_le : PosRatLe lo.toDyadic.2.1 1 lo.toDyadic.2.2 rLo 1 (-P) := by
                let q := min (-P) lo.toDyadic.2.2
                have heq := (posRatEq_iff_common _ _ _ _ _ _ q (by omega) (by omega)).mp hlo_eq
                rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                simp only [Nat.mul_one] at heq ⊢
                rw [← heq]; exact Nat.mul_le_mul_right _ hvlo_le
              exact posRatLe_trans (by omega) (by omega) (by omega) hlo_le hIn.2.2.2.1
            · unfold fpLe
              simp only [hhi_nan, hr_nan, Bool.not_false, Bool.true_and]
              rw [compareNonNaN_same_sign_ne_gt (by rw [hIn.2.1, hhi_ok.2.1])]
              right; simp only [hIn.2.1, Bool.false_eq_true, ↓reduceIte]
              rw [← posRatLe_toDyadic_iff hIn.1 hIn.2.2.1 hhi_ok.1 hhi_ok.2.2]
              have hhi_le : PosRatLe rHi 1 (-P) hi.toDyadic.2.1 1 hi.toDyadic.2.2 := by
                let q := min (-P) hi.toDyadic.2.2
                have heq := (posRatEq_iff_common _ _ _ _ _ _ q (by omega) (by omega)).mp hhi_eq
                rw [posRatLe_iff_common _ _ _ _ _ _ q (by omega) (by omega)]
                simp only [Nat.mul_one] at heq ⊢
                rw [← heq]; exact Nat.mul_le_mul_right _ hvhi_le
              exact posRatLe_trans (by omega) (by omega) (by omega) hIn.2.2.2.2 hhi_le
        · simp at hall

end FormatPolymorphicSoundness

/-! ### 7. General `fp_interval` Tactic (Automatic Reflection into `FPExpr fmt`) -/

open Lean Meta Elab Tactic

/-- Reflect a Lean `IEEEFloat fmt` expression into `FPExpr fmt` (unfolding user `def`s like `finvsqrt`
    automatically via `whnf` / `zetaDelta`!). -/
private partial def reflectFPExpr (fmtExpr : Expr) (xFVar : FVarId) (e : Expr) : MetaM Expr := do
  let e ← whnfCore e
  let e := e.consumeMData
  -- 1. Input variable `x`
  if e == mkFVar xFVar then
    return mkApp (mkConst ``FPExpr.var) fmtExpr
  -- 2. Constant (does not depend on `x`)
  if !e.containsFVar xFVar then
    return mkApp2 (mkConst ``FPExpr.const) fmtExpr e
  -- 3. `IEEEFloat.abs`
  if e.isAppOf ``IEEEFloat.abs then
    let args := e.getAppArgs
    let sub ← reflectFPExpr fmtExpr xFVar args[args.size - 1]!
    return mkApp2 (mkConst ``FPExpr.abs) fmtExpr sub
  -- 4. `IEEEFloat.add`
  if e.isAppOf ``IEEEFloat.add then
    let args := e.getAppArgs
    let rm := args[args.size - 3]!
    let e₁ ← reflectFPExpr fmtExpr xFVar args[args.size - 2]!
    let e₂ ← reflectFPExpr fmtExpr xFVar args[args.size - 1]!
    return mkApp4 (mkConst ``FPExpr.add) fmtExpr rm e₁ e₂
  -- 5. `IEEEFloat.sub`
  if e.isAppOf ``IEEEFloat.sub then
    let args := e.getAppArgs
    let rm := args[args.size - 3]!
    let e₁ ← reflectFPExpr fmtExpr xFVar args[args.size - 2]!
    let e₂ ← reflectFPExpr fmtExpr xFVar args[args.size - 1]!
    return mkApp4 (mkConst ``FPExpr.sub) fmtExpr rm e₁ e₂
  -- 6. `IEEEFloat.mul`
  if e.isAppOf ``IEEEFloat.mul then
    let args := e.getAppArgs
    let rm := args[args.size - 3]!
    let e₁ ← reflectFPExpr fmtExpr xFVar args[args.size - 2]!
    let e₂ ← reflectFPExpr fmtExpr xFVar args[args.size - 1]!
    return mkApp4 (mkConst ``FPExpr.mul) fmtExpr rm e₁ e₂
  -- 7. `IEEEFloat.mk (BitVec.ofNat _ c - (sub.bits >>> 1))`
  if e.isAppOf ``IEEEFloat.mk then
    let inner := e.getAppArgs[e.getAppArgs.size - 1]!.consumeMData
    if inner.isAppOf ``HSub.hSub then
      let subArgs := inner.getAppArgs
      let lhs := subArgs[subArgs.size - 2]!.consumeMData
      let rhs := subArgs[subArgs.size - 1]!.consumeMData
      if lhs.isAppOf ``BitVec.ofNat && rhs.isAppOf ``HShiftRight.hShiftRight then
        let cExpr := lhs.getAppArgs[lhs.getAppArgs.size - 1]!
        let rhsArgs := rhs.getAppArgs
        let bitsArg := rhsArgs[rhsArgs.size - 2]!.consumeMData
        if bitsArg.isAppOf ``IEEEFloat.bits then
          let floatArg := bitsArg.getAppArgs[bitsArg.getAppArgs.size - 1]!
          let sub ← reflectFPExpr fmtExpr xFVar floatArg
          return mkApp3 (mkConst ``FPExpr.bitSubShift1) fmtExpr cExpr sub
  -- 8. Unfold user-defined helper functions (like `finvsqrt`) and retry!
  if let some e' ← unfoldDefinition? e then
    return ← reflectFPExpr fmtExpr xFVar e'
  throwError "fp_interval: could not reflect expression:\n{e}"

/-- `fp_interval` (or `fp_interval N` to specify bisection depth `N` for large formats):
    Automatically proves `fpLe lo expr = true ∧ fpLe expr hi = true` for ALL positive normal
    `x : IEEEFloat fmt` in ANY `[ValidFormat fmt]` using format-polymorphic kernel-checked
    interval arithmetic! -/
syntax "fp_interval" (num)? : tactic

elab_rules : tactic
  | `(tactic| fp_interval $[$n?:num]?) => do
    evalTactic (← `(tactic| try dsimp only))
    evalTactic (← `(tactic| intros))
    evalTactic (← `(tactic| try dsimp only))
    withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      let some (leftGoal, rightGoal) := tgt.and?
        | throwError "fp_interval: expected goal of the form `fpLe lo expr = true ∧ fpLe expr hi = true`"
      let some (_, lhs1, _) := leftGoal.eq? | throwError "fp_interval: expected `fpLe lo expr = true`"
      let some (_, lhs2, _) := rightGoal.eq? | throwError "fp_interval: expected `fpLe expr hi = true`"
      unless lhs1.isAppOf ``fpLe && lhs2.isAppOf ``fpLe do
        throwError "fp_interval: expected `fpLe` bounds on both sides of `∧`"
      let args1 := lhs1.getAppArgs
      let args2 := lhs2.getAppArgs
      let fmtExpr := args1[0]!
      let loExpr := args1[1]!
      let expr := args1[2]!
      let hiExpr := args2[2]!
      -- Find the `IEEEFloat fmt` input variable `x` in context
      let lctx ← getLCtx
      let mut xFVar? : Option FVarId := none
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ty.isAppOf ``IEEEFloat && expr.containsFVar decl.fvarId then
          xFVar? := some decl.fvarId
          break
      let some xFVar := xFVar? | throwError "fp_interval: could not find input `IEEEFloat` variable in context"
      -- Reflect `expr` into `FPExpr fmt`
      let reflected ← reflectFPExpr fmtExpr xFVar expr
      let eStx ← Lean.PrettyPrinter.delab reflected
      let loStx ← Lean.PrettyPrinter.delab loExpr
      let hiStx ← Lean.PrettyPrinter.delab hiExpr
      let xId : TSyntax `term := mkIdent (← xFVar.getDecl).userName
      -- Determine whether to use exact point-domain verification (small minifloats: `totalBits ≤ 10`)
      -- or symbolic-scale interval bisection (larger formats: FP16, BF16, FP32, FP64, ...).
      let condExpr := mkApp2 (mkConst ``Nat.ble) (mkApp (mkConst ``FloatFormat.totalBits) fmtExpr) (mkNatLit 10)
      let useExact ← withTransparency .all <| isDefEq condExpr (mkConst ``Bool.true)
      if useExact then
        evalTactic (← `(tactic|
          exact verify_posNormal_exact ($eStx) ($loStx) ($hiStx) (by decide) ($xId) (by assumption) (by assumption)))
      else
        let fuel := match n? with
          | some lit => lit.getNat
          | none => 12
        let fuelStx := Syntax.mkNumLit (toString fuel)
        evalTactic (← `(tactic|
          exact verify_posNormal_compiled ($eStx) ($loStx) ($hiStx) $fuelStx
            (by decide)
            ⟨by decide, by decide, by decide⟩
            ⟨by decide, by decide, by decide⟩
            (by decide) (by decide)
            ($xId) (by assumption) (by assumption)))

end FpTactics.Interval
