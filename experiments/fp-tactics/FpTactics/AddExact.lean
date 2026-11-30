import FpTactics.Order

/-!
# Exact Dyadic Semantics of `IEEEFloat.add` (Sticky-Bit Soundness) & Signed Rounding

Proves:
1. `roundExact_perturb_pos` / `roundExact_perturb_neg`: perturbing a finite non-zero float `x`
   by any `0 < δ < 2^(ex - 3)` depends only on the direction (`+` or `-`), not on `δ`.
2. `add_fin_eq_roundExact`: `IEEEFloat.add rm x y` for finite non-zero `x, y` ALWAYS equals
   `roundExact` of the exact dyadic sum `ax + ay` at `min ex ey` (proving the sticky-bit
   short-circuit optimization in `IEEEFloat.add` is 100% exact!).
3. `signedRound_mono`: `roundSigned fmt rm s₁ e ≤ roundSigned fmt rm s₂ e` whenever `s₁ ≤ s₂` (as `Int`),
   for ALL `ValidFormat fmt` and ALL rounding modes `rm`.
-/

namespace FpTactics

open LeanNanoLlvm
open ValidFormat

section StickySoundness

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

/-- Exact signed dyadic rounding of `v * 2^e` (handling `v = 0` with IEEE-754 sign rule). -/
def roundSigned (fmt : FloatFormat) (rm : RoundingMode) (v : Int) (e : Int) : IEEEFloat fmt :=
  if v == 0 then IEEEFloat.zero fmt (rm == .RTN)
  else IEEEFloat.roundExact fmt rm (v < 0) v.natAbs 1 e

/-- For any finite non-zero float `x` with `x.toDyadic = (sx, mx, ex)`:
    `mx > 0`, `mx < 2^(sigBits + 1)`, `ex ≥ eMin - sigBits`, and
    either (`x` subnormal: `ex = eMin - sigBits ∧ mx < 2^sigBits`)
    or (`x` normal: `2^sigBits ≤ mx < 2^(sigBits+1) ∧ ex + sigBits ≥ eMin`). -/
theorem toDyadic_bounds {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false) :
    let (_, mx, ex) := x.toDyadic
    mx > 0 ∧ mx < 2 ^ (fmt.sigBits + 1) ∧ ex ≥ fmt.eMin - (fmt.sigBits : Int) ∧
    ((ex = fmt.eMin - (fmt.sigBits : Int) ∧ mx < 2 ^ fmt.sigBits) ∨
     (2 ^ fmt.sigBits ≤ mx ∧ mx < 2 ^ (fmt.sigBits + 1) ∧ ex + (fmt.sigBits : Int) ≥ fmt.eMin)) := by
  unfold IEEEFloat.toDyadic
  simp only [effExp_eq]
  split
  · rename_i he0
    dsimp only
    have hsig_pos : x.rawSig > 0 := by
      unfold IEEEFloat.isZero at hnz
      simp only [effExp_eq, he0, Bool.true_and, beq_eq_false_iff_ne] at hnz; omega
    have hsig_lt := rawSig_lt x
    have hlt2 : x.rawSig < 2 ^ (fmt.sigBits + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]; omega
    exact ⟨hsig_pos, hlt2, Int.le_refl _, Or.inl ⟨rfl, hsig_lt⟩⟩
  · rename_i he_ne0
    dsimp only
    have hre_pos : x.rawExp > 0 := by
      have : x.rawExp ≠ 0 := fun h => he_ne0 (beq_iff_eq.mpr h); omega
    have hsig_lt := rawSig_lt x
    have hor : (1 <<< fmt.sigBits) ||| x.rawSig = 2 ^ fmt.sigBits + x.rawSig := by
      have := nat_shiftLeft_or_eq_add (b := 1) hsig_lt; simpa [Nat.one_mul] using this
    rw [hor]
    have hpos : 2 ^ fmt.sigBits + x.rawSig > 0 := by have := Nat.two_pow_pos fmt.sigBits; omega
    have hlt2 : 2 ^ fmt.sigBits + x.rawSig < 2 ^ (fmt.sigBits + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]; omega
    refine ⟨hpos, hlt2, ?_, Or.inr ⟨by omega, hlt2, ?_⟩⟩
    · simp only [FloatFormat.eMin]; omega
    · simp only [FloatFormat.eMin]; omega

/-- Core sticky-bit lemma (same-sign perturbation):
    For any `x` finite non-zero with `x.toDyadic = (sx, mx, ex)`, and any two perturbations
    `0 < r₁ < 2^(k₁ - 3)`, `0 < r₂ < 2^(k₂ - 3)` (with `k₁, k₂ ≥ 4`),
    `roundExact fmt rm s (mx * 2^k₁ + r₁) 1 (ex - k₁) = roundExact fmt rm s (mx * 2^k₂ + r₂) 1 (ex - k₂)`. -/
theorem roundExact_perturb_add (rm : RoundingMode) (s : Bool)
    {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false)
    {k₁ k₂ r₁ r₂ : Nat} (hk₁ : k₁ ≥ 4) (hk₂ : k₂ ≥ 4)
    (hr₁_pos : r₁ > 0) (hr₁_lt : r₁ < 2 ^ (k₁ - 3))
    (hr₂_pos : r₂ > 0) (hr₂_lt : r₂ < 2 ^ (k₂ - 3)) :
    let (_, mx, ex) := x.toDyadic
    IEEEFloat.roundExact fmt rm s (mx * 2 ^ k₁ + r₁) 1 (ex - (k₁ : Int)) =
    IEEEFloat.roundExact fmt rm s (mx * 2 ^ k₂ + r₂) 1 (ex - (k₂ : Int)) := by
  have hb := toDyadic_bounds hfin hnz
  generalize hx_td : x.toDyadic = td at hb ⊢
  rcases td with ⟨sx, mx, ex⟩
  rcases hb with ⟨hmx_pos, hmx_lt, hex_ge, hcases⟩
  dsimp only
  -- Both inputs have `log2(mx * 2^k + r) = mx.log2 + k`, so `e = mx.log2 + ex`!
  have hlog_add : ∀ {k r : Nat}, k ≥ 4 → r < 2 ^ (k - 3) →
      (mx * 2 ^ k + r).log2 = mx.log2 + k := by
    intro k r hk hr
    have ⟨hlo, hhi⟩ := nat_log2_bounds hmx_pos
    apply nat_log2_eq_of_bounds
    · rw [Nat.pow_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hlo) (Nat.le_add_right _ _)
    · have hr_lt' : r < 2 ^ k := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : (mx + 1) * 2 ^ k ≤ 2 ^ (mx.log2 + 1) * 2 ^ k := Nat.mul_le_mul_right _ hhi
      have h2 : 2 ^ (mx.log2 + 1) * 2 ^ k = 2 ^ (mx.log2 + k + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  have hpos1 : mx * 2 ^ k₁ + r₁ > 0 := by omega
  have hpos2 : mx * 2 ^ k₂ + r₂ > 0 := by omega
  have he1 : IEEEFloat.floorLog2Rat (mx * 2 ^ k₁ + r₁) 1 + (ex - (k₁ : Int)) = (mx.log2 : Int) + ex := by
    rw [floorLog2Rat_den_one hpos1, hlog_add hk₁ hr₁_lt]; omega
  have he2 : IEEEFloat.floorLog2Rat (mx * 2 ^ k₂ + r₂) 1 + (ex - (k₂ : Int)) = (mx.log2 : Int) + ex := by
    rw [floorLog2Rat_den_one hpos2, hlog_add hk₂ hr₂_lt]; omega
  -- And in BOTH subnormal and normal cases, `q = ex`!
  have hq_eq : (if (mx.log2 : Int) + ex < fmt.eMin then fmt.eMin - (fmt.sigBits : Int)
      else (mx.log2 : Int) + ex - (fmt.sigBits : Int)) = ex := by
    rcases hcases with ⟨hex_eq, hmx_s⟩ | ⟨hmx_lo, hmx_hi, hex_n⟩
    · have hlog_lt : mx.log2 < fmt.sigBits := by
        have ⟨hlo, _⟩ := nat_log2_bounds hmx_pos
        by_cases h : mx.log2 < fmt.sigBits
        · exact h
        · have : 2 ^ fmt.sigBits ≤ 2 ^ mx.log2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hlt : (mx.log2 : Int) + ex < fmt.eMin := by omega
      simp only [hlt, ↓reduceIte]; omega
    · have hlog_eq : mx.log2 = fmt.sigBits := nat_log2_eq_of_bounds hmx_lo hmx_hi
      have hns : ¬((mx.log2 : Int) + ex < fmt.eMin) := by omega
      simp only [hns, ↓reduceIte]; omega
  unfold IEEEFloat.roundExact
  have hnz1 : (mx * 2 ^ k₁ + r₁ == 0 || (1 : Nat) == 0) = false := by
    rw [beq_false_of_ne (by omega)]; rfl
  have hnz2 : (mx * 2 ^ k₂ + r₂ == 0 || (1 : Nat) == 0) = false := by
    rw [beq_false_of_ne (by omega)]; rfl
  simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte, he1, he2]
  by_cases h1 : (mx.log2 : Int) + ex > fmt.eMax + 1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (mx.log2 : Int) + ex < fmt.eMin - (fmt.sigBits : Int) - 2
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      -- In the main branch, both have `q = ex`, so `shift₁ = -k₁ < 0` and `shift₂ = -k₂ < 0`!
      have hsh1 : ¬(ex - (k₁ : Int) - ex ≥ 0) := by omega
      have hsh2 : ¬(ex - (k₂ : Int) - ex ≥ 0) := by omega
      have hto1 : (-(ex - (k₁ : Int) - ex)).toNat = k₁ := by omega
      have hto2 : (-(ex - (k₂ : Int) - ex)).toNat = k₂ := by omega
      have hdiv_mod : ∀ {k r : Nat}, k ≥ 4 → r > 0 → r < 2 ^ (k - 3) →
          (mx * 2 ^ k + r) / (1 <<< k) = mx ∧
          (mx * 2 ^ k + r) % (1 <<< k) = r ∧
          2 * r < 1 <<< k := by
        intro k r hk hrp hrl
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        have hr_lt' : r < 2 ^ k := Nat.lt_of_lt_of_le hrl (Nat.pow_le_pow_right (by omega) (by omega))
        have h2r : 2 * r < 2 ^ k := by
          have : 2 * 2 ^ (k - 3) ≤ 2 ^ k := by
            calc 2 * 2 ^ (k - 3) = 2 ^ ((k - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        refine ⟨?_, ?_, h2r⟩
        · rw [Nat.mul_comm mx (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
              Nat.div_eq_of_lt hr_lt', Nat.add_zero]
        · rw [Nat.mul_comm mx (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt']
      have ⟨hq1, hrem1, h2r1⟩ := hdiv_mod hk₁ hr₁_pos hr₁_lt
      have ⟨hq2, hrem2, h2r2⟩ := hdiv_mod hk₂ hr₂_pos hr₂_lt
      have hru : IEEEFloat.shouldRoundUp rm s mx r₁ (1 <<< k₁) =
                 IEEEFloat.shouldRoundUp rm s mx r₂ (1 <<< k₂) := by
        unfold IEEEFloat.shouldRoundUp
        have hz1 : (r₁ == 0) = false := beq_false_of_ne (by omega)
        have hz2 : (r₂ == 0) = false := beq_false_of_ne (by omega)
        simp only [hz1, hz2, Bool.false_eq_true, ↓reduceIte]
        cases rm with
        | RTZ => rfl
        | RTP => rfl
        | RTN => rfl
        | RNA =>
          have h1' : ¬(2 * r₁ ≥ 1 <<< k₁) := by omega
          have h2' : ¬(2 * r₂ ≥ 1 <<< k₂) := by omega
          simp [h1', h2']
        | RNE =>
          have h1' : ¬(2 * r₁ > 1 <<< k₁) := by omega
          have h2' : ¬(2 * r₂ > 1 <<< k₂) := by omega
          simp [h1', h2', h2r1, h2r2]
      have hquot' :
          (let q : Int := if (mx.log2 : Int) + ex < fmt.eMin then fmt.eMin - ↑fmt.sigBits else (mx.log2 : Int) + ex - ↑fmt.sigBits
           let p := if ex - ↑k₁ - q ≥ 0 then ((mx * 2 ^ k₁ + r₁) <<< (ex - ↑k₁ - q).toNat, 1) else (mx * 2 ^ k₁ + r₁, 1 <<< (-(ex - ↑k₁ - q)).toNat)
           if IEEEFloat.shouldRoundUp rm s (p.1 / p.2) (p.1 % p.2) p.2 = true then p.1 / p.2 + 1 else p.1 / p.2) =
          (let q : Int := if (mx.log2 : Int) + ex < fmt.eMin then fmt.eMin - ↑fmt.sigBits else (mx.log2 : Int) + ex - ↑fmt.sigBits
           let p := if ex - ↑k₂ - q ≥ 0 then ((mx * 2 ^ k₂ + r₂) <<< (ex - ↑k₂ - q).toNat, 1) else (mx * 2 ^ k₂ + r₂, 1 <<< (-(ex - ↑k₂ - q)).toNat)
           if IEEEFloat.shouldRoundUp rm s (p.1 / p.2) (p.1 % p.2) p.2 = true then p.1 / p.2 + 1 else p.1 / p.2) := by
        dsimp only
        rw [hq_eq]
        simp only [hsh1, hsh2, ↓reduceIte, hto1, hto2, hq1, hq2, hrem1, hrem2, hru]
      exact congrArg (fun quot' =>
        if (mx.log2 : Int) + ex < fmt.eMin then
          if quot' == 0 then IEEEFloat.zero fmt s
          else if quot' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0
          else IEEEFloat.pack fmt s 0 quot'
        else
          let carryLimit := 1 <<< fmt.precision
          if quot' ≥ carryLimit then
            let e' := (mx.log2 : Int) + ex + 1
            if e' > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s (e' + (fmt.bias : Int)).toNat 0
          else
            if (mx.log2 : Int) + ex > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s ((mx.log2 : Int) + ex + (fmt.bias : Int)).toNat (quot' - (1 <<< fmt.sigBits))) hquot'

/-- Core sticky-bit lemma (opposite-sign perturbation):
    For any `x` finite non-zero with `x.toDyadic = (sx, mx, ex)`, and any two perturbations
    `0 < r₁ < 2^(k₁ - 3)`, `0 < r₂ < 2^(k₂ - 3)` (with `k₁, k₂ ≥ 4`),
    `roundExact fmt rm s (mx * 2^k₁ - r₁) 1 (ex - k₁) = roundExact fmt rm s (mx * 2^k₂ - r₂) 1 (ex - k₂)`. -/
theorem roundExact_perturb_sub (rm : RoundingMode) (s : Bool)
    {x : IEEEFloat fmt} (hfin : x.isFinite = true) (hnz : x.isZero = false)
    {k₁ k₂ r₁ r₂ : Nat} (hk₁ : k₁ ≥ 4) (hk₂ : k₂ ≥ 4)
    (hr₁_pos : r₁ > 0) (hr₁_lt : r₁ < 2 ^ (k₁ - 3))
    (hr₂_pos : r₂ > 0) (hr₂_lt : r₂ < 2 ^ (k₂ - 3)) :
    let (_, mx, ex) := x.toDyadic
    IEEEFloat.roundExact fmt rm s (mx * 2 ^ k₁ - r₁) 1 (ex - (k₁ : Int)) =
    IEEEFloat.roundExact fmt rm s (mx * 2 ^ k₂ - r₂) 1 (ex - (k₂ : Int)) := by
  have hb := toDyadic_bounds hfin hnz
  generalize hx_td : x.toDyadic = td at hb ⊢
  rcases td with ⟨sx, mx, ex⟩
  rcases hb with ⟨hmx_pos, hmx_lt, hex_ge, hcases⟩
  dsimp only
  -- Split on whether `mx` is an exact power of 2 (`mx = 2 ^ mx.log2`) or strictly greater!
  have ⟨hmx_lo, hmx_hi⟩ := nat_log2_bounds hmx_pos
  have hlog_sub : ∀ {k r : Nat}, k ≥ 4 → r > 0 → r < 2 ^ (k - 3) →
      (mx * 2 ^ k - r).log2 =
        if mx = 2 ^ mx.log2 then mx.log2 + k - 1 else mx.log2 + k := by
    intro k r hk hrp hrl
    have hr_lt' : r < 2 ^ k := Nat.lt_of_lt_of_le hrl (Nat.pow_le_pow_right (by omega) (by omega))
    have h2r : 2 * r < 2 ^ k := by
      have : 2 * 2 ^ (k - 3) ≤ 2 ^ k := by
        calc 2 * 2 ^ (k - 3) = 2 ^ ((k - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    by_cases hpow2 : mx = 2 ^ mx.log2
    · rw [if_pos hpow2]
      generalize mx.log2 = lm at hpow2 ⊢
      apply nat_log2_eq_of_bounds
      · have h1 : 2 ^ (lm + k - 1) + 2 ^ (lm + k - 1) = 2 ^ lm * 2 ^ k := by
          rw [← Nat.two_mul, Nat.mul_comm 2, ← Nat.pow_succ, ← Nat.pow_add]
          congr 1; omega
        have h2 : 2 ^ (k - 1) ≤ 2 ^ (lm + k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
          calc 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow2]; omega
      · have h1 : 2 ^ (lm + k - 1 + 1) = 2 ^ lm * 2 ^ k := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 2 ^ lm * 2 ^ k > 0 := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        rw [hpow2, h1]; omega
    · simp only [hpow2, ↓reduceIte]
      apply nat_log2_eq_of_bounds
      · have hgt : 2 ^ mx.log2 + 1 ≤ mx := by omega
        have h1 : (2 ^ mx.log2 + 1) * 2 ^ k ≤ mx * 2 ^ k := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at h1
        omega
      · have h1 : mx * 2 ^ k < 2 ^ (mx.log2 + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hmx_hi (Nat.two_pow_pos k)
        have h2 : 2 ^ (mx.log2 + 1) * 2 ^ k = 2 ^ (mx.log2 + k + 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
  have hpos1 : mx * 2 ^ k₁ - r₁ > 0 := by
    have : 2 ^ k₁ ≤ mx * 2 ^ k₁ := Nat.le_mul_of_pos_left _ hmx_pos
    have : r₁ < 2 ^ k₁ := Nat.lt_of_lt_of_le hr₁_lt (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hpos2 : mx * 2 ^ k₂ - r₂ > 0 := by
    have : 2 ^ k₂ ≤ mx * 2 ^ k₂ := Nat.le_mul_of_pos_left _ hmx_pos
    have : r₂ < 2 ^ k₂ := Nat.lt_of_lt_of_le hr₂_lt (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  let eVal : Int := (if mx = 2 ^ mx.log2 then (mx.log2 : Int) - 1 else (mx.log2 : Int)) + ex
  have he1 : IEEEFloat.floorLog2Rat (mx * 2 ^ k₁ - r₁) 1 + (ex - (k₁ : Int)) = eVal := by
    rw [floorLog2Rat_den_one hpos1, hlog_sub hk₁ hr₁_pos hr₁_lt]
    dsimp only [eVal]; split <;> omega
  have he2 : IEEEFloat.floorLog2Rat (mx * 2 ^ k₂ - r₂) 1 + (ex - (k₂ : Int)) = eVal := by
    rw [floorLog2Rat_den_one hpos2, hlog_sub hk₂ hr₂_pos hr₂_lt]
    dsimp only [eVal]; split <;> omega
  -- Key fact: `q` is EITHER `ex` or `ex - 1`!
  let qVal : Int := if eVal < fmt.eMin then fmt.eMin - (fmt.sigBits : Int) else eVal - (fmt.sigBits : Int)
  have hq_cases : qVal = ex ∨ qVal = ex - 1 := by
    dsimp only [qVal, eVal]
    rcases hcases with ⟨hex_eq, hmx_s⟩ | ⟨hmx_lo', hmx_hi', hex_n⟩
    · have hlog_lt : mx.log2 < fmt.sigBits := by
        by_cases h : mx.log2 < fmt.sigBits
        · exact h
        · have : 2 ^ fmt.sigBits ≤ 2 ^ mx.log2 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      have hlt : (if mx = 2 ^ mx.log2 then (mx.log2 : Int) - 1 else (mx.log2 : Int)) + ex < fmt.eMin := by
        split <;> omega
      simp only [hlt, ↓reduceIte]; left; omega
    · have hlog_eq : mx.log2 = fmt.sigBits := nat_log2_eq_of_bounds hmx_lo' hmx_hi'
      by_cases hsub : (if mx = 2 ^ mx.log2 then (mx.log2 : Int) - 1 else (mx.log2 : Int)) + ex < fmt.eMin
      · simp only [hsub, ↓reduceIte]
        -- Only possible when `mx = 2^sigBits` and `ex + sigBits = eMin`, so `eMin - sigBits = ex`!
        split at hsub
        · left; omega
        · omega
      · simp only [hsub, ↓reduceIte]
        split
        · right; omega
        · left; omega
  unfold IEEEFloat.roundExact
  have hnz1 : (mx * 2 ^ k₁ - r₁ == 0 || (1 : Nat) == 0) = false := by
    rw [beq_false_of_ne (by omega)]; rfl
  have hnz2 : (mx * 2 ^ k₂ - r₂ == 0 || (1 : Nat) == 0) = false := by
    rw [beq_false_of_ne (by omega)]; rfl
  simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte, he1, he2]
  by_cases h1 : eVal > fmt.eMax + 1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : eVal < fmt.eMin - (fmt.sigBits : Int) - 2
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      -- In both `qVal = ex` and `qVal = ex - 1`, `shift = ex - k - qVal` is negative (`-k` or `-(k-1)`),
      -- and `quot` is identical (`mx - 1` or `2*mx - 1`), `rem > 0`, and `2 * rem > d'`!
      have hquot' :
          (let p := if ex - ↑k₁ - qVal ≥ 0 then ((mx * 2 ^ k₁ - r₁) <<< (ex - ↑k₁ - qVal).toNat, 1) else (mx * 2 ^ k₁ - r₁, 1 <<< (-(ex - ↑k₁ - qVal)).toNat)
           if IEEEFloat.shouldRoundUp rm s (p.1 / p.2) (p.1 % p.2) p.2 = true then p.1 / p.2 + 1 else p.1 / p.2) =
          (let p := if ex - ↑k₂ - qVal ≥ 0 then ((mx * 2 ^ k₂ - r₂) <<< (ex - ↑k₂ - qVal).toNat, 1) else (mx * 2 ^ k₂ - r₂, 1 <<< (-(ex - ↑k₂ - qVal)).toNat)
           if IEEEFloat.shouldRoundUp rm s (p.1 / p.2) (p.1 % p.2) p.2 = true then p.1 / p.2 + 1 else p.1 / p.2) := by
        dsimp only
        have hsub_div : ∀ {k r sh mult : Nat}, k ≥ 4 → r > 0 → r < 2 ^ (k - 3) →
            sh ≥ 3 → mx * 2 ^ k = mult * 2 ^ sh → mult ≥ 1 → 2 * r < 2 ^ sh →
            (mx * 2 ^ k - r) / (1 <<< sh) = mult - 1 ∧
            (mx * 2 ^ k - r) % (1 <<< sh) = 2 ^ sh - r ∧
            2 * (2 ^ sh - r) > 1 <<< sh := by
          intro k r sh mult hk hrp hrl hsh hmul hm1 h2r
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          have hr_lt_sh : r < 2 ^ sh := by omega
          have hrew : mx * 2 ^ k - r = (mult - 1) * 2 ^ sh + (2 ^ sh - r) := by
            rw [hmul]
            have : mult * 2 ^ sh = (mult - 1) * 2 ^ sh + 2 ^ sh := by
              calc mult * 2 ^ sh = ((mult - 1) + 1) * 2 ^ sh := by congr 1; omega
                _ = (mult - 1) * 2 ^ sh + 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]
            omega
          have hrem_lt : 2 ^ sh - r < 2 ^ sh := by omega
          refine ⟨?_, ?_, by omega⟩
          · rw [hrew, Nat.mul_comm (mult - 1), Nat.mul_add_div (Nat.two_pow_pos sh),
                Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
          · rw [hrew, Nat.mul_comm (mult - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
        have hru_gt : ∀ (q : Nat) {r₁' d₁' r₂' d₂' : Nat},
            r₁' > 0 → 2 * r₁' > d₁' → r₂' > 0 → 2 * r₂' > d₂' →
            IEEEFloat.shouldRoundUp rm s q r₁' d₁' = IEEEFloat.shouldRoundUp rm s q r₂' d₂' := by
          intro q r₁' d₁' r₂' d₂' hp1 hg1 hp2 hg2
          unfold IEEEFloat.shouldRoundUp
          have hz1 : (r₁' == 0) = false := beq_false_of_ne (by omega)
          have hz2 : (r₂' == 0) = false := beq_false_of_ne (by omega)
          simp only [hz1, hz2, Bool.false_eq_true, ↓reduceIte]
          cases rm with
          | RTZ => rfl
          | RTP => rfl
          | RTN => rfl
          | RNA =>
            have h1' : 2 * r₁' ≥ d₁' := by omega
            have h2' : 2 * r₂' ≥ d₂' := by omega
            simp [h1', h2']
          | RNE => simp [hg1, hg2]
        rcases hq_cases with hq_ex | hq_ex1
        · rw [hq_ex]
          have hsh1 : ¬(ex - ↑k₁ - ex ≥ 0) := by omega
          have hsh2 : ¬(ex - ↑k₂ - ex ≥ 0) := by omega
          have hto1 : (-(ex - ↑k₁ - ex)).toNat = k₁ := by omega
          have hto2 : (-(ex - ↑k₂ - ex)).toNat = k₂ := by omega
          simp only [hsh1, hsh2, ↓reduceIte, hto1, hto2]
          have h2r1 : 2 * r₁ < 2 ^ k₁ := by
            have : 2 * 2 ^ (k₁ - 3) ≤ 2 ^ k₁ := by
              calc 2 * 2 ^ (k₁ - 3) = 2 ^ ((k₁ - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h2r2 : 2 * r₂ < 2 ^ k₂ := by
            have : 2 * 2 ^ (k₂ - 3) ≤ 2 ^ k₂ := by
              calc 2 * 2 ^ (k₂ - 3) = 2 ^ ((k₂ - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have ⟨hq1, hrem1, hg1⟩ := hsub_div hk₁ hr₁_pos hr₁_lt (by omega) rfl hmx_pos h2r1
          have ⟨hq2, hrem2, hg2⟩ := hsub_div hk₂ hr₂_pos hr₂_lt (by omega) rfl hmx_pos h2r2
          rw [hq1, hq2, hrem1, hrem2, hru_gt (mx - 1) (by omega) hg1 (by omega) hg2]
        · rw [hq_ex1]
          have hsh1 : ¬(ex - ↑k₁ - (ex - 1) ≥ 0) := by omega
          have hsh2 : ¬(ex - ↑k₂ - (ex - 1) ≥ 0) := by omega
          have hto1 : (-(ex - ↑k₁ - (ex - 1))).toNat = k₁ - 1 := by omega
          have hto2 : (-(ex - ↑k₂ - (ex - 1))).toNat = k₂ - 1 := by omega
          simp only [hsh1, hsh2, ↓reduceIte, hto1, hto2]
          have h2r1 : 2 * r₁ < 2 ^ (k₁ - 1) := by
            have : 2 * 2 ^ (k₁ - 3) ≤ 2 ^ (k₁ - 1) := by
              calc 2 * 2 ^ (k₁ - 3) = 2 ^ ((k₁ - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ 2 ^ (k₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h2r2 : 2 * r₂ < 2 ^ (k₂ - 1) := by
            have : 2 * 2 ^ (k₂ - 3) ≤ 2 ^ (k₂ - 1) := by
              calc 2 * 2 ^ (k₂ - 3) = 2 ^ ((k₂ - 3) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ 2 ^ (k₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hmul1 : mx * 2 ^ k₁ = (2 * mx) * 2 ^ (k₁ - 1) := by
            have : 2 ^ k₁ = 2 * 2 ^ (k₁ - 1) := by
              calc 2 ^ k₁ = 2 ^ ((k₁ - 1) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (k₁ - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [this]; ac_rfl
          have hmul2 : mx * 2 ^ k₂ = (2 * mx) * 2 ^ (k₂ - 1) := by
            have : 2 ^ k₂ = 2 * 2 ^ (k₂ - 1) := by
              calc 2 ^ k₂ = 2 ^ ((k₂ - 1) + 1) := by congr 1; omega
                _ = 2 * 2 ^ (k₂ - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            rw [this]; ac_rfl
          have ⟨hq1, hrem1, hg1⟩ := hsub_div hk₁ hr₁_pos hr₁_lt (by omega) hmul1 (by omega) h2r1
          have ⟨hq2, hrem2, hg2⟩ := hsub_div hk₂ hr₂_pos hr₂_lt (by omega) hmul2 (by omega) h2r2
          rw [hq1, hq2, hrem1, hrem2, hru_gt (2 * mx - 1) (by omega) hg1 (by omega) hg2]
      exact congrArg (fun quot' =>
        if eVal < fmt.eMin then
          if quot' == 0 then IEEEFloat.zero fmt s
          else if quot' ≥ 1 <<< fmt.sigBits then IEEEFloat.pack fmt s 1 0
          else IEEEFloat.pack fmt s 0 quot'
        else
          let carryLimit := 1 <<< fmt.precision
          if quot' ≥ carryLimit then
            let e' := eVal + 1
            if e' > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s (e' + (fmt.bias : Int)).toNat 0
          else
            if eVal > fmt.eMax then IEEEFloat.overflowResult fmt rm s
            else IEEEFloat.pack fmt s (eVal + (fmt.bias : Int)).toNat (quot' - (1 <<< fmt.sigBits))) hquot'

/-- **Exact Dyadic Semantics of `IEEEFloat.add` (Sticky-Bit Soundness)**:
    For ANY finite non-zero `x, y : IEEEFloat fmt` (in ANY `ValidFormat fmt` and ANY `rm`),
    `IEEEFloat.add rm x y` equals `roundSigned` of the exact dyadic sum `ax + ay` at `min ex ey`!
    This eliminates the sticky-bit short-circuit branches completely! -/
theorem add_fin_eq_roundSigned (rm : RoundingMode) {x y : IEEEFloat fmt}
    (hx_fin : x.isFinite = true) (hx_nz : x.isZero = false)
    (hy_fin : y.isFinite = true) (hy_nz : y.isZero = false) :
    let (sx, mx, ex) := x.toDyadic
    let (sy, my, ey) := y.toDyadic
    let minE := min ex ey
    let ax : Int := (if sx then -1 else 1) * (mx : Int) * ((1 : Nat) <<< (ex - minE).toNat)
    let ay : Int := (if sy then -1 else 1) * (my : Int) * ((1 : Nat) <<< (ey - minE).toNat)
    IEEEFloat.add rm x y = roundSigned fmt rm (ax + ay) minE := by
  have hxn : x.isNaN = false := by
    have := isFinite_iff_not_nan_and_not_inf x; rw [hx_fin] at this
    cases h : x.isNaN
    · rfl
    · rw [h] at this; cases this
  have hxi : x.isInf = false := by
    have := isFinite_iff_not_nan_and_not_inf x; rw [hx_fin, hxn] at this
    cases h : x.isInf
    · rfl
    · rw [h] at this; cases this
  have hyn : y.isNaN = false := by
    have := isFinite_iff_not_nan_and_not_inf y; rw [hy_fin] at this
    cases h : y.isNaN
    · rfl
    · rw [h] at this; cases this
  have hyi : y.isInf = false := by
    have := isFinite_iff_not_nan_and_not_inf y; rw [hy_fin, hyn] at this
    cases h : y.isInf
    · rfl
    · rw [h] at this; cases this
  have hbx := toDyadic_bounds hx_fin hx_nz
  have hby := toDyadic_bounds hy_fin hy_nz
  unfold IEEEFloat.add roundSigned
  simp only [hxn, hyn, hxi, hyi, hx_nz, hy_nz, Bool.or_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]
  generalize hx_td : x.toDyadic = tdx at hbx ⊢
  generalize hy_td : y.toDyadic = tdy at hby ⊢
  rcases tdx with ⟨sx, mx, ex⟩
  rcases tdy with ⟨sy, my, ey⟩
  rcases hbx with ⟨hmx_pos, hmx_lt, _, _⟩
  rcases hby with ⟨hmy_pos, hmy_lt, _, _⟩
  dsimp only
  let gapLimit : Int := (fmt.precision : Int) + 4
  by_cases hgt : ex - ey > (fmt.precision : Int) + 4
  · -- Branch 1: `ex - ey > gapLimit`, sticky bit compresses `y`!
    simp only [hgt, ↓reduceIte]
    have hmin : min ex ey = ey := Int.min_eq_right (by omega)
    have hgx : gapLimit.toNat = fmt.sigBits + 5 := by simp only [gapLimit, FloatFormat.precision]; omega
    have hd_ge : (ex - ey).toNat ≥ fmt.sigBits + 6 := by simp only [FloatFormat.precision] at hgt; omega
    have hmy_lt_d : my < 2 ^ ((ex - ey).toNat - 3) := by
      have : 2 ^ (fmt.sigBits + 1) ≤ 2 ^ ((ex - ey).toNat - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h1_lt_g : 1 < 2 ^ (gapLimit.toNat - 3) := by
      rw [hgx]; have : 2 ^ 2 ≤ 2 ^ (fmt.sigBits + 5 - 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hex_sub_g : ex - ((fmt.precision : Int) + 4) = ex - (gapLimit.toNat : Int) := by
      simp only [gapLimit]; omega
    have hex_sub_d : ey = ex - ((ex - ey).toNat : Int) := by omega
    rw [hmin, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero, Int.ofNat_one, Int.mul_one]
    have hshift_eq : ((1 : Nat) <<< (ex - ey).toNat : Int) = (2 ^ (ex - ey).toNat : Nat) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hshift_g : ∀ (a : Int), a <<< ((fmt.precision : Int) + 4).toNat = a * (2 ^ gapLimit.toNat : Nat) := by
      intro a; exact Int.shiftLeft_eq a gapLimit.toNat
    have hmx_big : mx * 2 ^ (ex - ey).toNat > my := by
      have h1 : 2 ^ (ex - ey).toNat ≤ mx * 2 ^ (ex - ey).toNat := Nat.le_mul_of_pos_left _ hmx_pos
      have h2 : 2 ^ ((ex - ey).toNat - 3) ≤ 2 ^ (ex - ey).toNat := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmx_big_g : mx * 2 ^ gapLimit.toNat > 1 := by
      have h1 : 2 ^ gapLimit.toNat ≤ mx * 2 ^ gapLimit.toNat := Nat.le_mul_of_pos_left _ hmx_pos
      have : 2 ^ 2 ≤ 2 ^ gapLimit.toNat := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hshift_eq]
    have hcast_d : (mx : Int) * (2 ^ (ex - ey).toNat : Nat) = ((mx * 2 ^ (ex - ey).toNat : Nat) : Int) :=
      (Int.natCast_mul _ _).symm
    have hcast_g : (mx : Int) * (2 ^ gapLimit.toNat : Nat) = ((mx * 2 ^ gapLimit.toNat : Nat) : Int) :=
      (Int.natCast_mul _ _).symm
    cases hsx : sx <;> cases hsy : sy
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, hshift_g, hcast_d, hcast_g]
      have hpos_sum : ((((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)) == 0) = false := beq_false_of_ne (by omega)
      have hlt_s1 : ¬((((mx * 2 ^ gapLimit.toNat : Nat) : Int) + 1) < 0) := by omega
      have hlt_s2 : ¬((((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)) < 0) := by omega
      have hna1 : (((mx * 2 ^ gapLimit.toNat : Nat) : Int) + 1).natAbs = mx * 2 ^ gapLimit.toNat + 1 := by omega
      have hna2 : (((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)).natAbs = mx * 2 ^ (ex - ey).toNat + my := by omega
      simp only [hpos_sum, hlt_s1, hlt_s2, decide_false, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
      have hp := roundExact_perturb_add rm false hx_fin hx_nz (k₁ := gapLimit.toNat) (k₂ := (ex - ey).toNat)
        (r₁ := 1) (r₂ := my) (by omega) (by omega) (by omega) h1_lt_g hmy_pos hmy_lt_d
      rw [hx_td] at hp; dsimp only at hp
      rw [hex_sub_g]; exact hp.trans (by rw [← hex_sub_d])
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul, hshift_g, hcast_d, hcast_g]
      have hpos_sum : ((((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)) == 0) = false := beq_false_of_ne (by omega)
      have hlt_s1 : ¬((((mx * 2 ^ gapLimit.toNat : Nat) : Int) + -1) < 0) := by omega
      have hlt_s2 : ¬((((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)) < 0) := by omega
      have hna1 : (((mx * 2 ^ gapLimit.toNat : Nat) : Int) + -1).natAbs = mx * 2 ^ gapLimit.toNat - 1 := by omega
      have hna2 : (((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)).natAbs = mx * 2 ^ (ex - ey).toNat - my := by omega
      simp only [hpos_sum, hlt_s1, hlt_s2, decide_false, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
      have hp := roundExact_perturb_sub rm false hx_fin hx_nz (k₁ := gapLimit.toNat) (k₂ := (ex - ey).toNat)
        (r₁ := 1) (r₂ := my) (by omega) (by omega) (by omega) h1_lt_g hmy_pos hmy_lt_d
      rw [hx_td] at hp; dsimp only at hp
      rw [hex_sub_g]; exact hp.trans (by rw [← hex_sub_d])
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul, hshift_g, hcast_d, hcast_g]
      have hpos_sum : ((-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)) == 0) = false := beq_false_of_ne (by omega)
      have hlt_s1 : (-((mx * 2 ^ gapLimit.toNat : Nat) : Int) + 1) < 0 := by omega
      have hlt_s2 : (-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)) < 0 := by omega
      have hna1 : (-((mx * 2 ^ gapLimit.toNat : Nat) : Int) + 1).natAbs = mx * 2 ^ gapLimit.toNat - 1 := by omega
      have hna2 : (-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + (my : Int)).natAbs = mx * 2 ^ (ex - ey).toNat - my := by omega
      simp only [hpos_sum, hlt_s1, hlt_s2, decide_true, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
      have hp := roundExact_perturb_sub rm true hx_fin hx_nz (k₁ := gapLimit.toNat) (k₂ := (ex - ey).toNat)
        (r₁ := 1) (r₂ := my) (by omega) (by omega) (by omega) h1_lt_g hmy_pos hmy_lt_d
      rw [hx_td] at hp; dsimp only at hp
      rw [hex_sub_g]; exact hp.trans (by rw [← hex_sub_d])
    · simp only [↓reduceIte, Int.neg_mul, Int.one_mul, hshift_g, hcast_d, hcast_g]
      have hpos_sum : ((-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)) == 0) = false := beq_false_of_ne (by omega)
      have hlt_s1 : (-((mx * 2 ^ gapLimit.toNat : Nat) : Int) + -1) < 0 := by omega
      have hlt_s2 : (-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)) < 0 := by omega
      have hna1 : (-((mx * 2 ^ gapLimit.toNat : Nat) : Int) + -1).natAbs = mx * 2 ^ gapLimit.toNat + 1 := by omega
      have hna2 : (-((mx * 2 ^ (ex - ey).toNat : Nat) : Int) + -(my : Int)).natAbs = mx * 2 ^ (ex - ey).toNat + my := by omega
      simp only [hpos_sum, hlt_s1, hlt_s2, decide_true, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
      have hp := roundExact_perturb_add rm true hx_fin hx_nz (k₁ := gapLimit.toNat) (k₂ := (ex - ey).toNat)
        (r₁ := 1) (r₂ := my) (by omega) (by omega) (by omega) h1_lt_g hmy_pos hmy_lt_d
      rw [hx_td] at hp; dsimp only at hp
      rw [hex_sub_g]; exact hp.trans (by rw [← hex_sub_d])
  · simp only [hgt, ↓reduceIte]
    by_cases hlt : ex - ey < -((fmt.precision : Int) + 4)
    · -- Branch 2: `ex - ey < -gapLimit`, symmetric sticky bit compresses `x`!
      simp only [hlt, ↓reduceIte]
      have hmin : min ex ey = ex := Int.min_eq_left (by omega)
      have hgx : gapLimit.toNat = fmt.sigBits + 5 := by simp only [gapLimit, FloatFormat.precision]; omega
      have hd_ge : (ey - ex).toNat ≥ fmt.sigBits + 6 := by simp only [FloatFormat.precision] at hlt; omega
      have hmx_lt_d : mx < 2 ^ ((ey - ex).toNat - 3) := by
        have : 2 ^ (fmt.sigBits + 1) ≤ 2 ^ ((ey - ex).toNat - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h1_lt_g : 1 < 2 ^ (gapLimit.toNat - 3) := by
        rw [hgx]; have : 2 ^ 2 ≤ 2 ^ (fmt.sigBits + 5 - 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
      have hey_sub_g : ey - ((fmt.precision : Int) + 4) = ey - (gapLimit.toNat : Int) := by
        simp only [gapLimit]; omega
      have hey_sub_d : ex = ey - ((ey - ex).toNat : Int) := by omega
      rw [hmin, Int.sub_self, Int.toNat_zero, Nat.shiftLeft_zero, Int.ofNat_one, Int.mul_one]
      have hshift_eq : ((1 : Nat) <<< (ey - ex).toNat : Int) = (2 ^ (ey - ex).toNat : Nat) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hshift_g : ∀ (a : Int), a <<< ((fmt.precision : Int) + 4).toNat = a * (2 ^ gapLimit.toNat : Nat) := by
        intro a; exact Int.shiftLeft_eq a gapLimit.toNat
      have hmy_big : my * 2 ^ (ey - ex).toNat > mx := by
        have h1 : 2 ^ (ey - ex).toNat ≤ my * 2 ^ (ey - ex).toNat := Nat.le_mul_of_pos_left _ hmy_pos
        have h2 : 2 ^ ((ey - ex).toNat - 3) ≤ 2 ^ (ey - ex).toNat := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hmy_big_g : my * 2 ^ gapLimit.toNat > 1 := by
        have h1 : 2 ^ gapLimit.toNat ≤ my * 2 ^ gapLimit.toNat := Nat.le_mul_of_pos_left _ hmy_pos
        have : 2 ^ 2 ≤ 2 ^ gapLimit.toNat := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [hshift_eq]
      have hcast_d : (my : Int) * (2 ^ (ey - ex).toNat : Nat) = ((my * 2 ^ (ey - ex).toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      have hcast_g : (my : Int) * (2 ^ gapLimit.toNat : Nat) = ((my * 2 ^ gapLimit.toNat : Nat) : Int) :=
        (Int.natCast_mul _ _).symm
      cases hsx : sx <;> cases hsy : sy
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, hshift_g, hcast_d, hcast_g]
        have hpos_sum : (((mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)) == 0) = false := beq_false_of_ne (by omega)
        have hlt_s1 : ¬((((my * 2 ^ gapLimit.toNat : Nat) : Int) + 1) < 0) := by omega
        have hlt_s2 : ¬(((mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)) < 0) := by omega
        have hna1 : (((my * 2 ^ gapLimit.toNat : Nat) : Int) + 1).natAbs = my * 2 ^ gapLimit.toNat + 1 := by omega
        have hna2 : ((mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)).natAbs = my * 2 ^ (ey - ex).toNat + mx := by omega
        simp only [hpos_sum, hlt_s1, hlt_s2, decide_false, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
        have hp := roundExact_perturb_add rm false hy_fin hy_nz (k₁ := gapLimit.toNat) (k₂ := (ey - ex).toNat)
          (r₁ := 1) (r₂ := mx) (by omega) (by omega) (by omega) h1_lt_g hmx_pos hmx_lt_d
        rw [hy_td] at hp; dsimp only at hp
        rw [hey_sub_g]; exact hp.trans (by rw [← hey_sub_d])
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul, hshift_g, hcast_d, hcast_g]
        have hpos_sum : (((mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)) == 0) = false := beq_false_of_ne (by omega)
        have hlt_s1 : (-((my * 2 ^ gapLimit.toNat : Nat) : Int) + 1) < 0 := by omega
        have hlt_s2 : ((mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)) < 0 := by omega
        have hna1 : (-((my * 2 ^ gapLimit.toNat : Nat) : Int) + 1).natAbs = my * 2 ^ gapLimit.toNat - 1 := by omega
        have hna2 : ((mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)).natAbs = my * 2 ^ (ey - ex).toNat - mx := by omega
        simp only [hpos_sum, hlt_s1, hlt_s2, decide_true, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
        have hp := roundExact_perturb_sub rm true hy_fin hy_nz (k₁ := gapLimit.toNat) (k₂ := (ey - ex).toNat)
          (r₁ := 1) (r₂ := mx) (by omega) (by omega) (by omega) h1_lt_g hmx_pos hmx_lt_d
        rw [hy_td] at hp; dsimp only at hp
        rw [hey_sub_g]; exact hp.trans (by rw [← hey_sub_d])
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul, hshift_g, hcast_d, hcast_g]
        have hpos_sum : ((-(mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)) == 0) = false := beq_false_of_ne (by omega)
        have hlt_s1 : ¬((((my * 2 ^ gapLimit.toNat : Nat) : Int) + -1) < 0) := by omega
        have hlt_s2 : ¬((-(mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)) < 0) := by omega
        have hna1 : (((my * 2 ^ gapLimit.toNat : Nat) : Int) + -1).natAbs = my * 2 ^ gapLimit.toNat - 1 := by omega
        have hna2 : (-(mx : Int) + ((my * 2 ^ (ey - ex).toNat : Nat) : Int)).natAbs = my * 2 ^ (ey - ex).toNat - mx := by omega
        simp only [hpos_sum, hlt_s1, hlt_s2, decide_false, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
        have hp := roundExact_perturb_sub rm false hy_fin hy_nz (k₁ := gapLimit.toNat) (k₂ := (ey - ex).toNat)
          (r₁ := 1) (r₂ := mx) (by omega) (by omega) (by omega) h1_lt_g hmx_pos hmx_lt_d
        rw [hy_td] at hp; dsimp only at hp
        rw [hey_sub_g]; exact hp.trans (by rw [← hey_sub_d])
      · simp only [↓reduceIte, Int.neg_mul, Int.one_mul, hshift_g, hcast_d, hcast_g]
        have hpos_sum : ((-(mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)) == 0) = false := beq_false_of_ne (by omega)
        have hlt_s1 : (-((my * 2 ^ gapLimit.toNat : Nat) : Int) + -1) < 0 := by omega
        have hlt_s2 : (-(mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)) < 0 := by omega
        have hna1 : (-((my * 2 ^ gapLimit.toNat : Nat) : Int) + -1).natAbs = my * 2 ^ gapLimit.toNat + 1 := by omega
        have hna2 : (-(mx : Int) + -((my * 2 ^ (ey - ex).toNat : Nat) : Int)).natAbs = my * 2 ^ (ey - ex).toNat + mx := by omega
        simp only [hpos_sum, hlt_s1, hlt_s2, decide_true, Bool.false_eq_true, ↓reduceIte, hna1, hna2]
        have hp := roundExact_perturb_add rm true hy_fin hy_nz (k₁ := gapLimit.toNat) (k₂ := (ey - ex).toNat)
          (r₁ := 1) (r₂ := mx) (by omega) (by omega) (by omega) h1_lt_g hmx_pos hmx_lt_d
        rw [hy_td] at hp; dsimp only at hp
        rw [hey_sub_g]; exact hp.trans (by rw [← hey_sub_d])
    · -- Branch 3: exact branch — literally `rfl`!
      simp only [hlt, ↓reduceIte]

/-! ### Universal Monotonicity of `roundSigned` -/

@[fp_simp] theorem roundSigned_isNaN (rm : RoundingMode) (v : Int) (e : Int) :
    (roundSigned fmt rm v e).isNaN = false := by
  unfold roundSigned; split <;> simp only [fp_simp]

/-- **Universal Monotonicity of `roundSigned`**:
    If `v₁ * 2^e₁ ≤ v₂ * 2^e₂` (as exact signed dyadic rationals), then
    `fpLe (roundSigned fmt rm v₁ e₁) (roundSigned fmt rm v₂ e₂) = true`! -/
theorem roundSigned_mono (rm : RoundingMode) {v₁ v₂ : Int} {e₁ e₂ : Int}
    (hle : v₁ * ((1 : Nat) <<< (e₁ - min e₁ e₂).toNat) ≤ v₂ * ((1 : Nat) <<< (e₂ - min e₁ e₂).toNat)) :
    fpLe (roundSigned fmt rm v₁ e₁) (roundSigned fmt rm v₂ e₂) = true := by
  unfold fpLe
  simp only [fp_simp, Bool.not_false, Bool.true_and]
  have hsh1 : ((1 : Nat) <<< (e₁ - min e₁ e₂).toNat : Int) > 0 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; have := Nat.two_pow_pos (e₁ - min e₁ e₂).toNat; omega
  have hsh2 : ((1 : Nat) <<< (e₂ - min e₁ e₂).toNat : Int) > 0 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; have := Nat.two_pow_pos (e₂ - min e₁ e₂).toNat; omega
  unfold roundSigned
  by_cases hv1 : v₁ = 0
  · subst hv1
    have hv2_ge : v₂ ≥ 0 := by
      have : (0 : Int) ≤ v₂ * ((1 : Nat) <<< (e₂ - min e₁ e₂).toNat) := by simpa using hle
      by_cases h : v₂ ≥ 0
      · exact h
      · have : v₂ * ((1 : Nat) <<< (e₂ - min e₁ e₂).toNat) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hsh2
        omega
    by_cases hv2 : v₂ = 0
    · subst hv2; simp only [beq_self_eq_true, ↓reduceIte, fp_simp]; rfl
    · have hnz2 : (v₂ == 0) = false := beq_false_of_ne hv2
      have hnl2 : ¬(v₂ < 0) := by omega
      simp only [beq_self_eq_true, hnz2, Bool.false_eq_true, hnl2, decide_false, ↓reduceIte]
      have hsign := roundExact_sign (fmt := fmt) rm false v₂.natAbs 1 e₂
      unfold IEEEFloat.compareNonNaN
      simp only [fp_simp, hsign]
      by_cases hz2 : (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).isZero = true
      · simp only [hz2, Bool.true_and, ↓reduceIte]; rfl
      · simp only [hz2, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        cases (rm == .RTN)
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hre_or : 0 < (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawExp ∨
              (0 = (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawExp ∧
               0 < (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawSig) := by
            unfold IEEEFloat.isZero at hz2
            simp only [fp_simp, Bool.and_eq_true, beq_iff_eq] at hz2; omega
          rcases hre_or with hre | ⟨hre, hrs⟩
          · have hcmp : compare 0 (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawExp = .lt := by
              simp only [compare, compareOfLessAndEq, hre, ↓reduceIte]
            rw [hcmp]; rfl
          · have hcmp : compare 0 (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawExp = .eq := by
              simp only [compare, compareOfLessAndEq, ← hre, Nat.lt_irrefl, ↓reduceIte]
            have hscmp : compare 0 (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).rawSig = .lt := by
              simp only [compare, compareOfLessAndEq, hrs, ↓reduceIte]
            rw [hcmp, hscmp]; rfl
        · rfl
  · have hnz1 : (v₁ == 0) = false := beq_false_of_ne hv1
    by_cases hv2 : v₂ = 0
    · subst hv2
      have hv1_lt : v₁ < 0 := by
        have : v₁ * ((1 : Nat) <<< (e₁ - min e₁ e₂).toNat) ≤ 0 := by simpa using hle
        by_cases h : v₁ < 0
        · exact h
        · have : v₁ * ((1 : Nat) <<< (e₁ - min e₁ e₂).toNat) > 0 := Int.mul_pos (by omega) hsh1
          omega
      simp only [hnz1, beq_self_eq_true, Bool.false_eq_true, hv1_lt, decide_true, ↓reduceIte]
      have hsign := roundExact_sign (fmt := fmt) rm true v₁.natAbs 1 e₁
      unfold IEEEFloat.compareNonNaN
      simp only [fp_simp, hsign]
      by_cases hz1 : (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).isZero = true
      · simp only [hz1, Bool.and_true, ↓reduceIte]; rfl
      · simp only [hz1, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        cases (rm == .RTN)
        · rfl
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hre_or : 0 < (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp ∨
              (0 = (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp ∧
               0 < (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawSig) := by
            unfold IEEEFloat.isZero at hz1
            simp only [fp_simp, Bool.and_eq_true, beq_iff_eq] at hz1; omega
          rcases hre_or with hre | ⟨hre, hrs⟩
          · have hcmp : compare (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp 0 = .gt := by
              simp only [compare, compareOfLessAndEq, show ¬((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp < 0) by omega,
                show ¬((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp = 0) by omega, ↓reduceIte]
            rw [hcmp]; rfl
          · have hcmp : compare (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawExp 0 = .eq := by
              simp only [compare, compareOfLessAndEq, ← hre, Nat.lt_irrefl, ↓reduceIte]
            have hscmp : compare (IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawSig 0 = .gt := by
              simp only [compare, compareOfLessAndEq, show ¬((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawSig < 0) by omega,
                show ¬((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).rawSig = 0) by omega, ↓reduceIte]
            rw [hcmp, hscmp]; rfl
    · have hnz2 : (v₂ == 0) = false := beq_false_of_ne hv2
      simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte]
      by_cases hs1 : v₁ < 0
      · by_cases hs2 : v₂ < 0
        · simp only [hs1, hs2, decide_true]
          have hpos : PosRatLe v₂.natAbs 1 e₂ v₁.natAbs 1 e₁ := by
            unfold PosRatLe
            rw [Int.min_comm e₂ e₁]
            simp only [Nat.mul_one]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul] at hle
            have hv1' : v₁ = -(v₁.natAbs : Int) := by omega
            have hv2' : v₂ = -(v₂.natAbs : Int) := by omega
            rw [hv1', hv2', Int.neg_mul, Int.neg_mul] at hle
            have hnat : ((v₂.natAbs * 2 ^ (e₂ - min e₁ e₂).toNat : Nat) : Int) ≤
                ((v₁.natAbs * 2 ^ (e₁ - min e₁ e₂).toNat : Nat) : Int) := by
              simp only [Int.natCast_mul]; omega
            exact Int.ofNat_le.mp hnat
          exact roundExact_mono_neg rm (by omega) (by omega) (by omega) (by omega) hpos
        · simp only [hs1, hs2, decide_true, decide_false]
          by_cases hzz : ((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).isZero &&
              (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).isZero) = true
          · unfold IEEEFloat.compareNonNaN; simp only [hzz, ↓reduceIte]; rfl
          · have hzzF : ((IEEEFloat.roundExact fmt rm true v₁.natAbs 1 e₁).isZero &&
                (IEEEFloat.roundExact fmt rm false v₂.natAbs 1 e₂).isZero) = false :=
              Bool.eq_false_iff.mpr hzz
            rw [compareNonNaN_sign_true_false (roundExact_sign _ _ _ _ _) (roundExact_sign _ _ _ _ _)
              (by rw [hzzF]; rfl)]; rfl
      · by_cases hs2 : v₂ < 0
        · have h1 : v₁ * ((1 : Nat) <<< (e₁ - min e₁ e₂).toNat) > 0 := Int.mul_pos (by omega) hsh1
          have h2 : v₂ * ((1 : Nat) <<< (e₂ - min e₁ e₂).toNat) < 0 := Int.mul_neg_of_neg_of_pos hs2 hsh2
          omega
        · simp only [hs1, hs2, decide_false]
          have hpos : PosRatLe v₁.natAbs 1 e₁ v₂.natAbs 1 e₂ := by
            unfold PosRatLe
            simp only [Nat.mul_one]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul] at hle
            have hv1' : v₁ = (v₁.natAbs : Int) := by omega
            have hv2' : v₂ = (v₂.natAbs : Int) := by omega
            rw [hv1', hv2'] at hle
            have hnat : ((v₁.natAbs * 2 ^ (e₁ - min e₁ e₂).toNat : Nat) : Int) ≤
                ((v₂.natAbs * 2 ^ (e₂ - min e₁ e₂).toNat : Nat) : Int) := by
              simp only [Int.natCast_mul]; omega
            exact Int.ofNat_le.mp hnat
          exact roundExact_mono_pos rm (by omega) (by omega) (by omega) (by omega) hpos

end StickySoundness

end FpTactics
