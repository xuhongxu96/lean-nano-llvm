import FpTactics.ValidFormat

/-!
# Bit-Level & Field-Level Theory of `IEEEFloat`

Proves format-polymorphic bit/field decomposition, `pack` round-trips, extensionality on
`(sign, rawExp, rawSig)`, classification lemmas, `neg`/`abs`/`copySign` algebra, and the
4-way IEEE-754 semantic case-split (`casesOnClass`) for any `ValidFormat fmt`.
-/

namespace FpTactics

open LeanNanoLlvm
open ValidFormat

section BitHelpers

private theorem nat_and_pow_sub_one (n k : Nat) : n &&& (2 ^ k - 1) = n % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod n k

private theorem nat_and_one (n : Nat) : n &&& 1 = n % 2 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod n 1

/-- Disjointness of bitwise OR for non-overlapping bitfields: if `a < 2 ^ k`, then
    `(b <<< k) ||| a = b * 2 ^ k + a`. -/
theorem nat_shiftLeft_or_eq_add {a b k : Nat} (ha : a < 2 ^ k) :
    (b <<< k) ||| a = b * 2 ^ k + a := by
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (b * 2 ^ k).testBit i = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
        Nat.mul_div_right _ (Nat.two_pow_pos i)]
      have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        calc 2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (k - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      simp
    have h2 : (b * 2 ^ k + a).testBit i = a.testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (b * 2 ^ k + a) / 2 ^ i = b * 2 ^ (k - i) + a / 2 ^ i := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.mul_add_div (Nat.two_pow_pos i)]
      rw [hdiv]
      have h2' : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        calc 2 ^ (k - i) = 2 ^ ((k - i - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (k - i - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [h2', ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]
      simp [Nat.add_mod]
    rw [h1, Bool.false_or, h2]
  · have ha' : a.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : (b * 2 ^ k + a).testBit i = (b * 2 ^ k).testBit i := by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hi' : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hi', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      rw [Nat.mul_comm b (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.add_zero, Nat.mul_div_right _ (Nat.two_pow_pos k)]
    rw [ha', Bool.or_false, h2]

end BitHelpers

section FieldTheory

variable {fmt : FloatFormat} [hv : ValidFormat fmt]

theorem rawSig_eq_mod (x : IEEEFloat fmt) : x.rawSig = x.bits.toNat % 2 ^ fmt.sigBits := by
  unfold IEEEFloat.rawSig
  rw [sigMask_eq, nat_and_pow_sub_one]

theorem rawSig_lt (x : IEEEFloat fmt) : x.rawSig < 2 ^ fmt.sigBits := by
  rw [rawSig_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rawExp_eq_div_mod (x : IEEEFloat fmt) :
    x.rawExp = (x.bits.toNat / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits := by
  unfold IEEEFloat.rawExp
  rw [fieldBits_eq, expMask_eq, Nat.shiftRight_eq_div_pow, nat_and_pow_sub_one]

theorem rawExp_lt (x : IEEEFloat fmt) : x.rawExp < 2 ^ fmt.expBits := by
  rw [rawExp_eq_div_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem sign_eq_div (x : IEEEFloat fmt) :
    x.sign = ((x.bits.toNat / 2 ^ (fmt.expBits + fmt.sigBits)) % 2 == 1) := by
  unfold IEEEFloat.sign
  rw [fieldBits_eq, Nat.shiftRight_eq_div_pow, nat_and_one]

theorem bits_toNat_lt (x : IEEEFloat fmt) :
    x.bits.toNat < 2 * 2 ^ (fmt.expBits + fmt.sigBits) := by
  refine Nat.lt_of_lt_of_eq x.bits.isLt ?_
  rw [totalBits_eq, show 1 + fmt.expBits + fmt.sigBits = (fmt.expBits + fmt.sigBits) + 1 by omega,
    Nat.pow_succ, Nat.mul_comm]

theorem sign_div_lt_two (x : IEEEFloat fmt) :
    x.bits.toNat / 2 ^ (fmt.expBits + fmt.sigBits) < 2 := by
  have hlt := bits_toNat_lt x
  exact Nat.div_lt_of_lt_mul (by omega)

/-- Exact arithmetic decomposition of `x.bits.toNat` into `(sign, rawExp, rawSig)`. -/
theorem bits_toNat_decomp (x : IEEEFloat fmt) :
    x.bits.toNat =
      (if x.sign then 2 ^ (fmt.expBits + fmt.sigBits) else 0) +
      x.rawExp * 2 ^ fmt.sigBits + x.rawSig := by
  rw [rawSig_eq_mod, rawExp_eq_div_mod, sign_eq_div]
  have hlt2 := sign_div_lt_two x
  generalize hn : x.bits.toNat = n at hlt2 ⊢
  have hSE : 2 ^ (fmt.expBits + fmt.sigBits) = 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
    Nat.pow_add 2 fmt.expBits fmt.sigBits
  have h1 : n = (n / 2 ^ fmt.sigBits) * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (2 ^ fmt.sigBits)).symm
  have h2 : n / 2 ^ fmt.sigBits =
      ((n / 2 ^ fmt.sigBits) / 2 ^ fmt.expBits) * 2 ^ fmt.expBits +
      (n / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (n / 2 ^ fmt.sigBits) (2 ^ fmt.expBits)).symm
  have hdiv : (n / 2 ^ fmt.sigBits) / 2 ^ fmt.expBits = n / (2 ^ fmt.expBits * 2 ^ fmt.sigBits) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ fmt.sigBits)]
  rw [hSE] at hlt2 ⊢
  match hq : n / (2 ^ fmt.expBits * 2 ^ fmt.sigBits) with
  | 0 =>
    simp only [Nat.zero_mod, beq_iff_eq, Nat.zero_ne_one, ↓reduceIte, Nat.zero_add]
    calc n = (n / 2 ^ fmt.sigBits) * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := h1
      _ = (((n / 2 ^ fmt.sigBits) / 2 ^ fmt.expBits) * 2 ^ fmt.expBits +
           (n / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := by rw [← h2]
      _ = (n / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := by
        rw [hdiv, hq]; simp
  | 1 =>
    simp only [Nat.one_mod, beq_self_eq_true, ↓reduceIte]
    calc n = (n / 2 ^ fmt.sigBits) * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := h1
      _ = (((n / 2 ^ fmt.sigBits) / 2 ^ fmt.expBits) * 2 ^ fmt.expBits +
           (n / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := by rw [← h2]
      _ = 2 ^ fmt.expBits * 2 ^ fmt.sigBits +
          (n / 2 ^ fmt.sigBits) % 2 ^ fmt.expBits * 2 ^ fmt.sigBits + n % 2 ^ fmt.sigBits := by
        rw [hdiv, hq]; simp [Nat.add_mul]
  | _ + 2 => omega

/-- Extensionality for `IEEEFloat`: two floats in a `ValidFormat` are equal iff their
    `sign`, `rawExp`, and `rawSig` fields agree. -/
theorem ext_fields {x y : IEEEFloat fmt}
    (hs : x.sign = y.sign) (he : x.rawExp = y.rawExp) (hm : x.rawSig = y.rawSig) :
    x = y := by
  cases x with | mk bx =>
  cases y with | mk by_ =>
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hx := bits_toNat_decomp ⟨bx⟩
  have hy := bits_toNat_decomp ⟨by_⟩
  simp only at hx hy hs he hm
  rw [hx, hy, hs, he, hm]

/-- Arithmetic value of `pack fmt s e m`. -/
theorem pack_bits_toNat (s : Bool) (e m : Nat) :
    (IEEEFloat.pack fmt s e m).bits.toNat =
      (if s then 2 ^ (fmt.expBits + fmt.sigBits) else 0) +
      (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits +
      (m % 2 ^ fmt.sigBits) := by
  unfold IEEEFloat.pack
  simp only [fieldBits_eq, hv.no_explicitInt, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Nat.or_zero, BitVec.toNat_ofNat, totalBits_eq, expMask_eq, sigMask_eq, nat_and_pow_sub_one]
  have hm : m % 2 ^ fmt.sigBits < 2 ^ fmt.sigBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have he : e % 2 ^ fmt.expBits < 2 ^ fmt.expBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hem : (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + m % 2 ^ fmt.sigBits <
      2 ^ (fmt.expBits + fmt.sigBits) := by
    rw [Nat.pow_add]
    have h1 : (e % 2 ^ fmt.expBits + 1) * 2 ^ fmt.sigBits ≤ 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
      Nat.mul_le_mul_right _ he
    have h2 : (e % 2 ^ fmt.expBits + 1) * 2 ^ fmt.sigBits =
        (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + 2 ^ fmt.sigBits := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have htot : 2 ^ (1 + fmt.expBits + fmt.sigBits) = 2 * 2 ^ (fmt.expBits + fmt.sigBits) := by
    rw [show 1 + fmt.expBits + fmt.sigBits = (fmt.expBits + fmt.sigBits) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  rw [Nat.or_assoc, nat_shiftLeft_or_eq_add hm]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_or, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp only [↓reduceIte]
    rw [nat_shiftLeft_or_eq_add hem, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
    omega

@[fp_simp] theorem pack_sign (s : Bool) (e m : Nat) :
    (IEEEFloat.pack fmt s e m).sign = s := by
  rw [sign_eq_div, pack_bits_toNat]
  have hm : m % 2 ^ fmt.sigBits < 2 ^ fmt.sigBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have he : e % 2 ^ fmt.expBits < 2 ^ fmt.expBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hem : (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + m % 2 ^ fmt.sigBits <
      2 ^ (fmt.expBits + fmt.sigBits) := by
    rw [Nat.pow_add]
    have h1 : (e % 2 ^ fmt.expBits + 1) * 2 ^ fmt.sigBits ≤ 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
      Nat.mul_le_mul_right _ he
    have h2 : (e % 2 ^ fmt.expBits + 1) * 2 ^ fmt.sigBits =
        (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + 2 ^ fmt.sigBits := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [Nat.div_eq_of_lt hem]; rfl
  · simp only [↓reduceIte]
    rw [Nat.add_assoc, Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hem]
    rfl

@[fp_simp] theorem pack_rawExp (s : Bool) (e m : Nat) :
    (IEEEFloat.pack fmt s e m).rawExp = e % 2 ^ fmt.expBits := by
  rw [rawExp_eq_div_mod, pack_bits_toNat]
  have hm : m % 2 ^ fmt.sigBits < 2 ^ fmt.sigBits := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hdiv : ((if s then 2 ^ (fmt.expBits + fmt.sigBits) else 0) +
      (e % 2 ^ fmt.expBits) * 2 ^ fmt.sigBits + m % 2 ^ fmt.sigBits) / 2 ^ fmt.sigBits =
      (if s then 2 ^ fmt.expBits else 0) + e % 2 ^ fmt.expBits := by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hm, Nat.add_zero]
    · simp only [↓reduceIte]
      have hpow : 2 ^ (fmt.expBits + fmt.sigBits) = 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
        Nat.pow_add 2 fmt.expBits fmt.sigBits
      rw [hpow, ← Nat.add_mul, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hm, Nat.add_zero]
  rw [hdiv]
  cases s
  · simp [Nat.mod_mod]
  · simp [Nat.add_mod, Nat.mod_mod]

@[fp_simp] theorem pack_rawSig (s : Bool) (e m : Nat) :
    (IEEEFloat.pack fmt s e m).rawSig = m % 2 ^ fmt.sigBits := by
  rw [rawSig_eq_mod, pack_bits_toNat]
  have hpow : 2 ^ (fmt.expBits + fmt.sigBits) = 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
    Nat.pow_add 2 fmt.expBits fmt.sigBits
  cases s
  · simp [Nat.add_mod, Nat.mul_mod]
  · rw [hpow]
    simp [Nat.add_mod, Nat.mul_mod]

theorem pack_rawExp_of_lt (s : Bool) {e : Nat} (he : e < 2 ^ fmt.expBits) (m : Nat) :
    (IEEEFloat.pack fmt s e m).rawExp = e := by
  rw [pack_rawExp, Nat.mod_eq_of_lt he]

theorem pack_rawSig_of_lt (s : Bool) (e : Nat) {m : Nat} (hm : m < 2 ^ fmt.sigBits) :
    (IEEEFloat.pack fmt s e m).rawSig = m := by
  rw [pack_rawSig, Nat.mod_eq_of_lt hm]

@[fp_simp] theorem pack_eta (x : IEEEFloat fmt) :
    IEEEFloat.pack fmt x.sign x.rawExp x.rawSig = x := by
  apply ext_fields
  · exact pack_sign _ _ _
  · exact pack_rawExp_of_lt _ (rawExp_lt x) _
  · exact pack_rawSig_of_lt _ _ (rawSig_lt x)

/-! ### Negation, Abs, CopySign Field Lemmas -/

theorem neg_bits_toNat (x : IEEEFloat fmt) :
    x.neg.bits.toNat =
      (if !x.sign then 2 ^ (fmt.expBits + fmt.sigBits) else 0) +
      x.rawExp * 2 ^ fmt.sigBits + x.rawSig := by
  have hdef : x.neg.bits.toNat =
      x.bits.toNat ^^^ ((1 % 2 ^ fmt.totalBits) <<< (fmt.expBits + fmt.sigBits) % 2 ^ fmt.totalBits) := by
    unfold IEEEFloat.neg
    rw [BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, fieldBits_eq]
  have htot : 2 ^ fmt.totalBits = 2 * 2 ^ (fmt.expBits + fmt.sigBits) := by
    rw [totalBits_eq, show 1 + fmt.expBits + fmt.sigBits = (fmt.expBits + fmt.sigBits) + 1 by omega,
      Nat.pow_succ, Nat.mul_comm]
  have h1lt : 1 < 2 ^ fmt.totalBits := by
    have := Nat.two_pow_pos (fmt.expBits + fmt.sigBits); omega
  have hshlt : 1 <<< (fmt.expBits + fmt.sigBits) < 2 ^ fmt.totalBits := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; have := Nat.two_pow_pos (fmt.expBits + fmt.sigBits); omega
  rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hshlt, Nat.shiftLeft_eq, Nat.one_mul] at hdef
  rw [hdef, bits_toNat_decomp x]
  have hlo : x.rawExp * 2 ^ fmt.sigBits + x.rawSig < 2 ^ (fmt.expBits + fmt.sigBits) := by
    rw [Nat.pow_add]
    have hre := rawExp_lt x
    have hrs := rawSig_lt x
    have h1 : (x.rawExp + 1) * 2 ^ fmt.sigBits ≤ 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
      Nat.mul_le_mul_right _ hre
    have h2 : (x.rawExp + 1) * 2 ^ fmt.sigBits = x.rawExp * 2 ^ fmt.sigBits + 2 ^ fmt.sigBits := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  generalize hk : fmt.expBits + fmt.sigBits = k at hlo ⊢
  generalize hlo_eq : x.rawExp * 2 ^ fmt.sigBits + x.rawSig = lo at hlo ⊢
  cases hs : x.sign
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.not_false]
    have hor : (1 <<< k) ||| lo = 2 ^ k + lo := by
      have := nat_shiftLeft_or_eq_add (b := 1) hlo; simpa using this
    rw [Nat.add_assoc, hlo_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i < k
    · have hneq : decide (k = i) = false := decide_eq_false (by omega)
      rw [hneq, Bool.xor_false]
      have hadd : (2 ^ k + lo).testBit i = lo.testBit i := by
        rw [← hor, Nat.testBit_or]
        have : (1 <<< k).testBit i = false := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]; simp; omega
        rw [this, Bool.false_or]
      exact hadd.symm
    · by_cases heq : i = k
      · subst heq
        have hlo0 : lo.testBit i = false := Nat.testBit_lt_two_pow hlo
        have hadd : (2 ^ i + lo).testBit i = true := by
          rw [← hor, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          simp
        simp [hlo0, hadd]
      · have hlo0 : lo.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega) (by omega)))
        have hadd0 : (2 ^ k + lo).testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 * 2 ^ k ≤ 2 ^ i := by
            calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hneq : decide (k = i) = false := decide_eq_false (by omega)
        simp [hlo0, hadd0, hneq]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.zero_add]
    have hor : (1 <<< k) ||| lo = 2 ^ k + lo := by
      have := nat_shiftLeft_or_eq_add (b := 1) hlo; simpa using this
    rw [Nat.add_assoc, hlo_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow, ← hor, Nat.testBit_or,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    by_cases heq : k = i
    · subst heq
      have hlo0 : lo.testBit k = false := Nat.testBit_lt_two_pow hlo
      simp [hlo0]
    · have hneq : decide (k = i) = false := decide_eq_false heq
      rw [hneq]; simp

theorem neg_eq_pack (x : IEEEFloat fmt) :
    x.neg = IEEEFloat.pack fmt (!x.sign) x.rawExp x.rawSig := by
  cases x with | mk bx =>
  apply congrArg IEEEFloat.mk
  apply BitVec.eq_of_toNat_eq
  have h1 := neg_bits_toNat (fmt := fmt) ⟨bx⟩
  have h2 := pack_bits_toNat (fmt := fmt) (!(⟨bx⟩ : IEEEFloat fmt).sign)
    (⟨bx⟩ : IEEEFloat fmt).rawExp (⟨bx⟩ : IEEEFloat fmt).rawSig
  rw [Nat.mod_eq_of_lt (rawExp_lt _), Nat.mod_eq_of_lt (rawSig_lt _)] at h2
  exact h1.trans h2.symm

@[fp_simp] theorem neg_sign (x : IEEEFloat fmt) : x.neg.sign = !x.sign := by
  rw [neg_eq_pack, pack_sign]

@[fp_simp] theorem neg_rawExp (x : IEEEFloat fmt) : x.neg.rawExp = x.rawExp := by
  rw [neg_eq_pack, pack_rawExp_of_lt _ (rawExp_lt x)]

@[fp_simp] theorem neg_rawSig (x : IEEEFloat fmt) : x.neg.rawSig = x.rawSig := by
  rw [neg_eq_pack, pack_rawSig_of_lt _ _ (rawSig_lt x)]

@[fp_simp] theorem neg_pack (s : Bool) (e m : Nat) :
    (IEEEFloat.pack fmt s e m).neg = IEEEFloat.pack fmt (!s) e m := by
  apply ext_fields <;> simp only [fp_simp]

omit hv in
@[fp_simp] theorem neg_neg (x : IEEEFloat fmt) : x.neg.neg = x :=
  IEEEFloat.neg_neg x

omit hv in
@[fp_simp] theorem neg_inj {x y : IEEEFloat fmt} : x.neg = y.neg ↔ x = y :=
  ⟨fun h => by have := congrArg IEEEFloat.neg h; simpa [neg_neg] using this, fun h => by rw [h]⟩

@[fp_simp] theorem neg_isZero (x : IEEEFloat fmt) : x.neg.isZero = x.isZero := by
  unfold IEEEFloat.isZero; simp only [fp_simp]

@[fp_simp] theorem neg_isSubnormal (x : IEEEFloat fmt) : x.neg.isSubnormal = x.isSubnormal := by
  unfold IEEEFloat.isSubnormal; simp only [fp_simp]

@[fp_simp] theorem neg_isNormal (x : IEEEFloat fmt) : x.neg.isNormal = x.isNormal := by
  unfold IEEEFloat.isNormal; simp only [fp_simp]

@[fp_simp] theorem neg_isFinite (x : IEEEFloat fmt) : x.neg.isFinite = x.isFinite := by
  unfold IEEEFloat.isFinite; simp only [fp_simp]

@[fp_simp] theorem neg_isInf (x : IEEEFloat fmt) : x.neg.isInf = x.isInf := by
  unfold IEEEFloat.isInf; simp only [fp_simp]

@[fp_simp] theorem neg_isNaN (x : IEEEFloat fmt) : x.neg.isNaN = x.isNaN := by
  unfold IEEEFloat.isNaN; simp only [fp_simp]

@[fp_simp] theorem neg_toDyadic (x : IEEEFloat fmt) :
    x.neg.toDyadic = (!x.sign, x.toDyadic.2.1, x.toDyadic.2.2) := by
  unfold IEEEFloat.toDyadic
  simp only [fp_simp]
  split <;> rfl

theorem abs_eq_pack (x : IEEEFloat fmt) :
    x.abs = IEEEFloat.pack fmt false x.rawExp x.rawSig := by
  have h1 : x.abs.bits.toNat = x.rawExp * 2 ^ fmt.sigBits + x.rawSig := by
    unfold IEEEFloat.abs
    simp only [fieldBits_eq, BitVec.toNat_ofNat, totalBits_eq,
      Nat.shiftLeft_eq, Nat.one_mul, nat_and_pow_sub_one]
    have hdecomp := bits_toNat_decomp x
    have hlo : x.rawExp * 2 ^ fmt.sigBits + x.rawSig < 2 ^ (fmt.expBits + fmt.sigBits) := by
      rw [Nat.pow_add]
      have hre := rawExp_lt x
      have hrs := rawSig_lt x
      have h1 : (x.rawExp + 1) * 2 ^ fmt.sigBits ≤ 2 ^ fmt.expBits * 2 ^ fmt.sigBits :=
        Nat.mul_le_mul_right _ hre
      have h2 : (x.rawExp + 1) * 2 ^ fmt.sigBits = x.rawExp * 2 ^ fmt.sigBits + 2 ^ fmt.sigBits := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have htot : 2 ^ (1 + fmt.expBits + fmt.sigBits) = 2 * 2 ^ (fmt.expBits + fmt.sigBits) := by
      rw [show 1 + fmt.expBits + fmt.sigBits = (fmt.expBits + fmt.sigBits) + 1 by omega,
        Nat.pow_succ, Nat.mul_comm]
    have hmod : x.bits.toNat % 2 ^ (fmt.expBits + fmt.sigBits) =
        x.rawExp * 2 ^ fmt.sigBits + x.rawSig := by
      rw [hdecomp]
      cases x.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlo]
      · simp only [↓reduceIte]
        rw [Nat.add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt hlo]
    rw [hmod, Nat.mod_eq_of_lt (by omega)]
  have h2 := pack_bits_toNat (fmt := fmt) false x.rawExp x.rawSig
  rw [Nat.mod_eq_of_lt (rawExp_lt x), Nat.mod_eq_of_lt (rawSig_lt x)] at h2
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h2
  cases hx : x.abs with | mk ba =>
  cases hp : IEEEFloat.pack fmt false x.rawExp x.rawSig with | mk bp =>
  rw [hx] at h1; rw [hp] at h2
  congr 1; exact BitVec.eq_of_toNat_eq (h1.trans h2.symm)

@[fp_simp] theorem abs_sign (x : IEEEFloat fmt) : x.abs.sign = false := by
  rw [abs_eq_pack, pack_sign]

@[fp_simp] theorem abs_rawExp (x : IEEEFloat fmt) : x.abs.rawExp = x.rawExp := by
  rw [abs_eq_pack, pack_rawExp_of_lt _ (rawExp_lt x)]

@[fp_simp] theorem abs_rawSig (x : IEEEFloat fmt) : x.abs.rawSig = x.rawSig := by
  rw [abs_eq_pack, pack_rawSig_of_lt _ _ (rawSig_lt x)]

@[fp_simp] theorem abs_abs (x : IEEEFloat fmt) : x.abs.abs = x.abs := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem abs_neg (x : IEEEFloat fmt) : x.neg.abs = x.abs := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem abs_isNaN (x : IEEEFloat fmt) : x.abs.isNaN = x.isNaN := by
  unfold IEEEFloat.isNaN; simp only [fp_simp]

@[fp_simp] theorem abs_isInf (x : IEEEFloat fmt) : x.abs.isInf = x.isInf := by
  unfold IEEEFloat.isInf; simp only [fp_simp]

@[fp_simp] theorem abs_isZero (x : IEEEFloat fmt) : x.abs.isZero = x.isZero := by
  unfold IEEEFloat.isZero; simp only [fp_simp]

@[fp_simp] theorem abs_isFinite (x : IEEEFloat fmt) : x.abs.isFinite = x.isFinite := by
  unfold IEEEFloat.isFinite; simp only [fp_simp]

@[fp_simp] theorem copySign_sign (mag sgn : IEEEFloat fmt) :
    (IEEEFloat.copySign mag sgn).sign = sgn.sign := by
  unfold IEEEFloat.copySign
  split
  · rename_i h; exact (beq_iff_eq.mp h)
  · rename_i h
    rw [neg_sign]
    cases hm : mag.sign <;> cases hs : sgn.sign <;> simp_all

@[fp_simp] theorem copySign_rawExp (mag sgn : IEEEFloat fmt) :
    (IEEEFloat.copySign mag sgn).rawExp = mag.rawExp := by
  unfold IEEEFloat.copySign
  split <;> simp only [fp_simp]

@[fp_simp] theorem copySign_rawSig (mag sgn : IEEEFloat fmt) :
    (IEEEFloat.copySign mag sgn).rawSig = mag.rawSig := by
  unfold IEEEFloat.copySign
  split <;> simp only [fp_simp]

@[fp_simp] theorem copySign_self (x : IEEEFloat fmt) :
    IEEEFloat.copySign x x = x := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem copySign_abs_left (x y : IEEEFloat fmt) :
    IEEEFloat.copySign x.abs y = IEEEFloat.copySign x y := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem copySign_neg_left (x y : IEEEFloat fmt) :
    IEEEFloat.copySign x.neg y = IEEEFloat.copySign x y := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem copySign_neg_right (x y : IEEEFloat fmt) :
    IEEEFloat.copySign x y.neg = (IEEEFloat.copySign x y).neg := by
  apply ext_fields <;> simp only [fp_simp]

@[fp_simp] theorem abs_copySign (x y : IEEEFloat fmt) :
    (IEEEFloat.copySign x y).abs = x.abs := by
  apply ext_fields <;> simp only [fp_simp]

/-! ### Standard Constructors: `zero`, `inf`, `one`, `two`, `halfVal`, `qNaN` -/

@[fp_simp] theorem zero_sign (s : Bool) : (IEEEFloat.zero fmt s).sign = s := by
  unfold IEEEFloat.zero; simp only [fp_simp]

@[fp_simp] theorem zero_rawExp (s : Bool) : (IEEEFloat.zero fmt s).rawExp = 0 := by
  unfold IEEEFloat.zero; rw [pack_rawExp, Nat.zero_mod]

@[fp_simp] theorem zero_rawSig (s : Bool) : (IEEEFloat.zero fmt s).rawSig = 0 := by
  unfold IEEEFloat.zero; rw [pack_rawSig, Nat.zero_mod]

@[fp_simp] theorem zero_isZero (s : Bool) : (IEEEFloat.zero fmt s).isZero = true := by
  unfold IEEEFloat.isZero; simp only [fp_simp, beq_self_eq_true, Bool.and_self]

@[fp_simp] theorem zero_isNaN (s : Bool) : (IEEEFloat.zero fmt s).isNaN = false := by
  have h := expMask_pos (fmt := fmt)
  unfold IEEEFloat.isNaN
  simp only [fp_simp, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem zero_isInf (s : Bool) : (IEEEFloat.zero fmt s).isInf = false := by
  have h := expMask_pos (fmt := fmt)
  unfold IEEEFloat.isInf
  simp only [fp_simp, Bool.not_false, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem zero_isFinite (s : Bool) : (IEEEFloat.zero fmt s).isFinite = true := by
  have h := expMask_pos (fmt := fmt)
  unfold IEEEFloat.isFinite
  simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne]
  omega

@[fp_simp] theorem neg_zero (s : Bool) : (IEEEFloat.zero fmt s).neg = IEEEFloat.zero fmt (!s) := by
  unfold IEEEFloat.zero; exact neg_pack s 0 0

@[fp_simp] theorem inf_sign (s : Bool) : (IEEEFloat.inf fmt s).sign = s := by
  unfold IEEEFloat.inf; simp only [fp_simp]

@[fp_simp] theorem inf_rawExp (s : Bool) : (IEEEFloat.inf fmt s).rawExp = fmt.expMask := by
  unfold IEEEFloat.inf
  rw [pack_rawExp_of_lt]
  rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega

@[fp_simp] theorem inf_rawSig (s : Bool) : (IEEEFloat.inf fmt s).rawSig = 0 := by
  unfold IEEEFloat.inf; rw [pack_rawSig, Nat.zero_mod]

@[fp_simp] theorem inf_isInf (s : Bool) : (IEEEFloat.inf fmt s).isInf = true := by
  unfold IEEEFloat.isInf; simp only [fp_simp, beq_self_eq_true, Bool.not_false, Bool.and_self]

@[fp_simp] theorem inf_isNaN (s : Bool) : (IEEEFloat.inf fmt s).isNaN = false := by
  unfold IEEEFloat.isNaN; simp only [fp_simp, bne_self_eq_false, Bool.and_false, Bool.or_false]

@[fp_simp] theorem inf_isZero (s : Bool) : (IEEEFloat.inf fmt s).isZero = false := by
  have h := expMask_pos (fmt := fmt)
  unfold IEEEFloat.isZero
  simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem inf_isFinite (s : Bool) : (IEEEFloat.inf fmt s).isFinite = false := by
  unfold IEEEFloat.isFinite; simp only [fp_simp, bne_self_eq_false, Bool.false_and]

@[fp_simp] theorem neg_inf (s : Bool) : (IEEEFloat.inf fmt s).neg = IEEEFloat.inf fmt (!s) := by
  unfold IEEEFloat.inf; exact neg_pack s fmt.expMask 0

@[fp_simp] theorem qNaN_isNaN (s : Bool) (p : Nat) : (IEEEFloat.qNaN fmt s p).isNaN = true := by
  unfold IEEEFloat.qNaN IEEEFloat.isNaN
  simp only [isPseudoNaN_eq_false, Bool.or_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rw [pack_rawExp_of_lt]; rw [expMask_eq]; have := pow_expBits_ge (fmt := fmt); omega
  · have hq : fmt.quietBit < 2 ^ fmt.sigBits := by
      have hle := quietBit_le_sigMask (fmt := fmt)
      have hge := pow_sigBits_ge (fmt := fmt)
      rw [sigMask_eq] at hle; omega
    have h1 : (p &&& fmt.sigMask) < 2 ^ fmt.sigBits := by
      rw [sigMask_eq, nat_and_pow_sub_one]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hlt : ((p &&& fmt.sigMask) ||| fmt.quietBit) < 2 ^ fmt.sigBits :=
      Nat.or_lt_two_pow h1 hq
    rw [pack_rawSig_of_lt _ _ hlt]
    intro h0
    have htb : (((p &&& fmt.sigMask) ||| fmt.quietBit)).testBit (fmt.sigBits - 1) = true := by
      rw [Nat.testBit_or, quietBit_eq, Nat.testBit_two_pow]; simp
    rw [h0] at htb; simp at htb

@[fp_simp] theorem one_sign (s : Bool) : (IEEEFloat.one fmt s).sign = s := by
  unfold IEEEFloat.one; simp only [fp_simp]

@[fp_simp] theorem one_rawExp (s : Bool) : (IEEEFloat.one fmt s).rawExp = fmt.bias := by
  unfold IEEEFloat.one
  rw [pack_rawExp_of_lt]
  have := bias_lt_expMask (fmt := fmt); rw [expMask_eq] at this; omega

@[fp_simp] theorem one_rawSig (s : Bool) : (IEEEFloat.one fmt s).rawSig = 0 := by
  unfold IEEEFloat.one; rw [pack_rawSig, Nat.zero_mod]

@[fp_simp] theorem one_isNaN (s : Bool) : (IEEEFloat.one fmt s).isNaN = false := by
  have := bias_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isNaN
  simp only [fp_simp, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem one_isInf (s : Bool) : (IEEEFloat.one fmt s).isInf = false := by
  have := bias_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isInf
  simp only [fp_simp, Bool.not_false, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem one_isZero (s : Bool) : (IEEEFloat.one fmt s).isZero = false := by
  have := bias_pos (fmt := fmt)
  unfold IEEEFloat.isZero
  simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem one_isFinite (s : Bool) : (IEEEFloat.one fmt s).isFinite = true := by
  have := bias_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isFinite
  simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne]
  omega

@[fp_simp] theorem neg_one (s : Bool) : (IEEEFloat.one fmt s).neg = IEEEFloat.one fmt (!s) := by
  unfold IEEEFloat.one; exact neg_pack s fmt.bias 0

@[fp_simp] theorem one_toDyadic (s : Bool) :
    (IEEEFloat.one fmt s).toDyadic = (s, 1 <<< fmt.sigBits, -(fmt.sigBits : Int)) := by
  unfold IEEEFloat.toDyadic
  have hb := bias_pos (fmt := fmt)
  have hne : (fmt.bias == 0) = false := beq_false_of_ne (by omega)
  simp only [fp_simp, hne, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
  congr 2; omega

@[fp_simp] theorem two_sign (s : Bool) : (IEEEFloat.two fmt s).sign = s := by
  unfold IEEEFloat.two; simp only [fp_simp]

@[fp_simp] theorem two_rawExp (s : Bool) : (IEEEFloat.two fmt s).rawExp = fmt.bias + 1 := by
  unfold IEEEFloat.two
  rw [pack_rawExp_of_lt]
  have := bias_add_one_lt_expMask (fmt := fmt); rw [expMask_eq] at this; omega

@[fp_simp] theorem two_rawSig (s : Bool) : (IEEEFloat.two fmt s).rawSig = 0 := by
  unfold IEEEFloat.two; rw [pack_rawSig, Nat.zero_mod]

@[fp_simp] theorem two_isNaN (s : Bool) : (IEEEFloat.two fmt s).isNaN = false := by
  have := bias_add_one_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isNaN
  simp only [fp_simp, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem two_isInf (s : Bool) : (IEEEFloat.two fmt s).isInf = false := by
  have := bias_add_one_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isInf
  simp only [fp_simp, Bool.not_false, Bool.and_true, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem two_isZero (s : Bool) : (IEEEFloat.two fmt s).isZero = false := by
  unfold IEEEFloat.isZero
  simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

@[fp_simp] theorem two_isFinite (s : Bool) : (IEEEFloat.two fmt s).isFinite = true := by
  have := bias_add_one_lt_expMask (fmt := fmt)
  unfold IEEEFloat.isFinite
  simp only [fp_simp, Bool.not_false, Bool.and_true, bne_iff_ne]
  omega

@[fp_simp] theorem neg_two (s : Bool) : (IEEEFloat.two fmt s).neg = IEEEFloat.two fmt (!s) := by
  unfold IEEEFloat.two; exact neg_pack s (fmt.bias + 1) 0

@[fp_simp] theorem two_toDyadic (s : Bool) :
    (IEEEFloat.two fmt s).toDyadic = (s, 1 <<< fmt.sigBits, 1 - (fmt.sigBits : Int)) := by
  unfold IEEEFloat.toDyadic
  have hne : (fmt.bias + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [fp_simp, hne, Bool.false_eq_true, ↓reduceIte, Nat.or_zero]
  congr 2; omega

@[fp_simp] theorem halfVal_sign (s : Bool) : (IEEEFloat.halfVal fmt s).sign = s := by
  unfold IEEEFloat.halfVal; split <;> simp only [fp_simp]

@[fp_simp] theorem halfVal_isNaN (s : Bool) : (IEEEFloat.halfVal fmt s).isNaN = false := by
  unfold IEEEFloat.halfVal IEEEFloat.isNaN
  split
  · have hlt : fmt.bias - 1 < fmt.expMask := by have := bias_lt_expMask (fmt := fmt); omega
    have hlt2 : fmt.bias - 1 < 2 ^ fmt.expBits := by rw [expMask_eq] at hlt; omega
    simp only [fp_simp, pack_rawExp_of_lt _ hlt2, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega
  · have hpos := expMask_pos (fmt := fmt)
    simp only [fp_simp, Nat.zero_mod, Bool.or_false, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega

@[fp_simp] theorem halfVal_isInf (s : Bool) : (IEEEFloat.halfVal fmt s).isInf = false := by
  unfold IEEEFloat.halfVal IEEEFloat.isInf
  split
  · have hlt : fmt.bias - 1 < fmt.expMask := by have := bias_lt_expMask (fmt := fmt); omega
    have hlt2 : fmt.bias - 1 < 2 ^ fmt.expBits := by rw [expMask_eq] at hlt; omega
    simp only [fp_simp, pack_rawExp_of_lt _ hlt2, Bool.not_false, Bool.and_true,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega
  · have hpos := expMask_pos (fmt := fmt)
    simp only [fp_simp, Nat.zero_mod, Bool.not_false, Bool.and_true,
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega

@[fp_simp] theorem halfVal_isZero (s : Bool) : (IEEEFloat.halfVal fmt s).isZero = false := by
  unfold IEEEFloat.halfVal IEEEFloat.isZero
  split
  · rename_i hge
    have hlt : fmt.bias - 1 < 2 ^ fmt.expBits := by
      have := bias_lt_expMask (fmt := fmt); rw [expMask_eq] at this; omega
    simp only [fp_simp, pack_rawExp_of_lt _ hlt, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    left; omega
  · have hq : 1 <<< (fmt.sigBits - 1) < 2 ^ fmt.sigBits := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have := hv.sigBits_ge
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have hqpos : 1 <<< (fmt.sigBits - 1) > 0 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    simp only [fp_simp, pack_rawSig_of_lt _ _ hq, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    right; omega

@[fp_simp] theorem halfVal_isFinite (s : Bool) : (IEEEFloat.halfVal fmt s).isFinite = true := by
  have h1 := halfVal_isNaN (fmt := fmt) s
  have h2 := halfVal_isInf (fmt := fmt) s
  unfold IEEEFloat.isNaN at h1
  unfold IEEEFloat.isInf at h2
  unfold IEEEFloat.isFinite
  simp only [fp_simp, Bool.or_false, Bool.not_false, Bool.and_true] at h1 h2 ⊢
  cases h : ((IEEEFloat.halfVal fmt s).rawExp == fmt.expMask) <;>
    simp_all [bne]

@[fp_simp] theorem halfVal_toDyadic (s : Bool) :
    (IEEEFloat.halfVal fmt s).toDyadic =
      if fmt.bias ≥ 2 then (s, 1 <<< fmt.sigBits, -1 - (fmt.sigBits : Int))
      else (s, 1 <<< (fmt.sigBits - 1), -(fmt.sigBits : Int)) := by
  unfold IEEEFloat.halfVal IEEEFloat.toDyadic
  split
  · rename_i hge
    have hlt : fmt.bias - 1 < 2 ^ fmt.expBits := by
      have := bias_lt_expMask (fmt := fmt); rw [expMask_eq] at this; omega
    have hne : (fmt.bias - 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [fp_simp, pack_rawExp_of_lt _ hlt, Nat.zero_mod, hne, Bool.false_eq_true,
      ↓reduceIte, Nat.or_zero]
    congr 2; omega
  · rename_i hlt
    have hb := bias_pos (fmt := fmt)
    have hq : 1 <<< (fmt.sigBits - 1) < 2 ^ fmt.sigBits := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have := hv.sigBits_ge
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [fp_simp, Nat.zero_mod, pack_rawSig_of_lt _ _ hq, beq_self_eq_true, ↓reduceIte,
      FloatFormat.eMin]
    congr 2; omega

/-! ### Classification Characterizations & 4-Way Semantic Case Split -/

theorem isZero_iff_eq_zero (x : IEEEFloat fmt) :
    x.isZero = true ↔ x = IEEEFloat.zero fmt x.sign := by
  constructor
  · intro hz
    unfold IEEEFloat.isZero at hz
    simp only [fp_simp, Bool.and_eq_true, beq_iff_eq] at hz
    apply ext_fields <;> simp only [fp_simp, hz.1, hz.2]
  · intro h; rw [h]; exact zero_isZero _

theorem isInf_iff_eq_inf (x : IEEEFloat fmt) :
    x.isInf = true ↔ x = IEEEFloat.inf fmt x.sign := by
  constructor
  · intro hi
    unfold IEEEFloat.isInf at hi
    simp only [fp_simp, Bool.not_false, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hi
    apply ext_fields <;> simp only [fp_simp, hi.1, hi.2]
  · intro h; rw [h]; exact inf_isInf _

theorem isFinite_iff_not_nan_and_not_inf (x : IEEEFloat fmt) :
    x.isFinite = (!x.isNaN && !x.isInf) := by
  unfold IEEEFloat.isFinite IEEEFloat.isNaN IEEEFloat.isInf
  simp only [fp_simp, Bool.not_false, Bool.and_true, Bool.or_false, bne]
  cases h1 : (x.rawExp == fmt.expMask) <;> cases h2 : (x.rawSig == 0) <;> rfl

theorem toDyadic_mantissa_pos {x : IEEEFloat fmt} (_hfin : x.isFinite = true) (hnz : x.isZero = false) :
    (x.toDyadic).2.1 > 0 := by
  unfold IEEEFloat.toDyadic
  simp only [effExp_eq]
  split
  · rename_i he0
    dsimp only
    unfold IEEEFloat.isZero at hnz
    simp only [effExp_eq, he0, Bool.true_and, beq_eq_false_iff_ne] at hnz
    omega
  · dsimp only
    have h1 : (1 <<< fmt.sigBits) ≥ 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow
    have hle : (1 <<< fmt.sigBits) ≤ (1 <<< fmt.sigBits) ||| x.rawSig :=
      Nat.left_le_or
    omega

omit hv in
theorem toDyadic_sign (x : IEEEFloat fmt) : (x.toDyadic).1 = x.sign := by
  unfold IEEEFloat.toDyadic; split <;> rfl

/-- 4-way semantic IEEE-754 case split on `x : IEEEFloat fmt`:
    1. `NaN` (`x.isNaN = true`)
    2. `Inf` (`x = inf fmt s`)
    3. `Zero` (`x = zero fmt s`)
    4. `FiniteNonZero` (`x.isFinite = true`, `x.isZero = false`, `x.isNaN = false`, `x.isInf = false`)
-/
theorem casesOnClass {motive : IEEEFloat fmt → Prop} (x : IEEEFloat fmt)
    (hNaN : ∀ x, x.isNaN = true → x.isInf = false → x.isZero = false → x.isFinite = false → motive x)
    (hInf : ∀ s, motive (IEEEFloat.inf fmt s))
    (hZero : ∀ s, motive (IEEEFloat.zero fmt s))
    (hFinNZ : ∀ x, x.isFinite = true → x.isZero = false → x.isNaN = false → x.isInf = false → motive x) :
    motive x := by
  by_cases hnan : x.isNaN = true
  · have hinf : x.isInf = false := by
      unfold IEEEFloat.isNaN at hnan
      unfold IEEEFloat.isInf
      simp only [fp_simp, Bool.or_false, Bool.not_false, Bool.and_true] at hnan ⊢
      cases h1 : (x.rawExp == fmt.expMask) <;> cases h2 : (x.rawSig == 0) <;> simp_all [bne]
    have hzero : x.isZero = false := by
      have hp := expMask_pos (fmt := fmt)
      unfold IEEEFloat.isNaN at hnan
      unfold IEEEFloat.isZero
      simp only [fp_simp, Bool.or_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnan
      simp only [fp_simp, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      left; omega
    have hfin : x.isFinite = false := by
      rw [isFinite_iff_not_nan_and_not_inf, hnan]; rfl
    exact hNaN x hnan hinf hzero hfin
  · have hnanF : x.isNaN = false := Bool.eq_false_iff.mpr hnan
    by_cases hinf : x.isInf = true
    · rw [(isInf_iff_eq_inf x).mp hinf]; exact hInf x.sign
    · have hinfF : x.isInf = false := Bool.eq_false_iff.mpr hinf
      by_cases hzero : x.isZero = true
      · rw [(isZero_iff_eq_zero x).mp hzero]; exact hZero x.sign
      · have hzeroF : x.isZero = false := Bool.eq_false_iff.mpr hzero
        have hfin : x.isFinite = true := by
          rw [isFinite_iff_not_nan_and_not_inf, hnanF, hinfF]; rfl
        exact hFinNZ x hfin hzeroF hnanF hinfF

end FieldTheory

end FpTactics
