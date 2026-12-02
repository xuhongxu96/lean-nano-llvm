import LeanNanoLlvm.Util.IEEEFloat

/-!
# Correctly rounded elementary functions

The libm intrinsics (`llvm.sin`, `llvm.exp`, `llvm.pow`, ...) are specified as "the same value as
the corresponding libm function". We model a correctly rounded libm (as LLVM's own libc and
CORE-MATH provide): the result is the exact real value of the function rounded to the format in
the given rounding mode, with the special values of C99 Annex F. This is a deterministic
function of the operands, so a call may be duplicated, removed or CSE'd (the intrinsics are
`memory(none)`), and it satisfies the identities LLVM folds by (`pow(x, 2) = x * x`,
`sin(-x) = -sin(x)`, results in the function's range).

## How a value is computed (Ziv's strategy)

For a finite operand, `f(x)` is enclosed in a rational interval `[lo, hi]` at a working
precision `q` (absolute error about `2^-q` after range reduction). If `lo` and `hi` round to the
same float, so does every value between them (rounding is monotone), in particular `f(x)`;
otherwise `q` is doubled. This terminates whenever `f(x)` is not itself a rounding boundary (a
float or a midpoint, a rational). By Lindemann–Weierstrass and Gelfond–Schneider, the functions
here take irrational values at the rational operands not handled exactly in advance: the
exceptional operands (`exp(0)`, `log(1)`, `log2(2^k)`, `log10(10^k)`, `exp2(k)`, `exp10(k)`,
`sinpi(k/2)`, `pow` with a rational result) are computed exactly. The precision is capped
(`zivFuel` doublings); past it the midpoint of the last enclosure is rounded, which no operand
reaches in practice.

## Enclosures

Every series below is evaluated in fixed point at scale `2^q`: a term is computed from the
previous one by a floor division, so it is below the true term by less than a small constant
(2 or 3 units, given the ratio of consecutive true terms is at most 1/2), and the series stops at
the first zero term, whose true value bounds the tail. Each kernel returns `(s - e, s + e)` with
`e` covering both, so the true sum lies within. Constants (π, ln 2, ln 10) come from Machin-like
arctangent series; arguments are reduced exactly against these enclosures (the reduced argument
is then an interval), and the monotonicity of the function on the reduced range turns the
endpoints' enclosures into one for the interval.
-/

namespace LeanNanoLlvm
namespace MathLib

/-! ## Rational helpers -/

/-- `2^e` as a rational, for any integer `e`. -/
def pow2 (e : Int) : Rat :=
  if e ≥ 0 then ((2 ^ e.toNat : Nat) : Rat) else mkRat 1 (2 ^ (-e).toNat)

/-- `n · 2^-q`. -/
def atScale (n : Int) (q : Nat) : Rat := mkRat n (2 ^ q)

/-- `⌊r · 2^q⌋`. -/
def floorAt (r : Rat) (q : Nat) : Int := (r.num * (2 ^ q : Nat)) / (r.den : Int)

/-- `⌈r · 2^q⌉`. -/
def ceilAt (r : Rat) (q : Nat) : Int := -((-r.num * (2 ^ q : Nat)) / (r.den : Int))

/-- `⌊r + 1/2⌋`, a nearest integer. -/
def roundInt (r : Rat) : Int := (2 * r.num + r.den) / (2 * r.den : Int)

/-- An integer `b` with `2^(b-1) ≤ |r| < 2^(b+1)` roughly: `log2 |num| - log2 den`, for sizing
precisions (any value close to `log2 |r|` will do). -/
def log2Approx (r : Rat) : Int := (Nat.log2 r.num.natAbs : Int) - (Nat.log2 r.den : Int)

/-- Interval negation. -/
def negI (i : Rat × Rat) : Rat × Rat := (-i.2, -i.1)

/-- `c · [lo, hi]` for an exact `c`. -/
def scaleI (c : Rat) (i : Rat × Rat) : Rat × Rat :=
  if c ≥ 0 then (c * i.1, c * i.2) else (c * i.2, c * i.1)

/-- Interval sum. -/
def addI (a b : Rat × Rat) : Rat × Rat := (a.1 + b.1, a.2 + b.2)

/-- Interval product. -/
def mulI (a b : Rat × Rat) : Rat × Rat :=
  let ps := [a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2]
  (ps.foldl min (a.1 * b.1), ps.foldl max (a.1 * b.1))

/-- Interval quotient; `none` when the divisor's interval contains 0. -/
def divI (a b : Rat × Rat) : Option (Rat × Rat) :=
  if b.1 > 0 || b.2 < 0 then
    let qs := [a.1 / b.1, a.1 / b.2, a.2 / b.1, a.2 / b.2]
    some (qs.foldl min (a.1 / b.1), qs.foldl max (a.1 / b.1))
  else none

/-! ## Fixed-point series kernels

All take and return integers at scale `2^q`. -/

/-- `Σ (±1)^k t_k` with `t_0` given and `t_{k+1} = ⌊t_k · num / den (k+1)⌋`, the signs
alternating when `alt`. Requires every true ratio `num / den k` to be at most 1/2: then each
computed term is below the true one by less than 2 (`e_{k+1} ≤ e_k / 2 + 1`), the first zero
term's true value is below 2 and bounds the tail by 4, so the true sum is within `2N + 4` of the
computed one (`N` terms). -/
def ratioSeries (t0 num : Nat) (den : Nat → Nat) (alt : Bool) (fuel : Nat) : Int × Int :=
  let rec go : Nat → Nat → Nat → Int → Nat → Int × Nat
    | 0, _, _, s, n => (s, n)
    | fuel + 1, k, t, s, n =>
      if t == 0 then (s, n)
      else
        let s' := if alt && k % 2 == 1 then s - t else s + t
        go fuel (k + 1) (t * num / den (k + 1)) s' (n + 1)
  let (s, n) := go fuel 0 t0 0 0
  let e : Int := 2 * n + 4
  (s - e, s + e)

/-- `Σ (±1)^k P_k / (2k+1)` with `P_0 = p0` and `P_{k+1} = ⌊P_k · num / den⌋` (true ratio at most
1/4): `atan`/`atanh`-type series. Each `P_k` is below the true one by less than 4/3 and each term
by less than 3; the tail after the first zero `P_N` is below 2: the true sum is within `3N + 4`. -/
def oddPowerSeries (p0 num den : Nat) (alt : Bool) (fuel : Nat) : Int × Int :=
  let rec go : Nat → Nat → Nat → Int → Nat → Int × Nat
    | 0, _, _, s, n => (s, n)
    | fuel + 1, k, p, s, n =>
      if p == 0 then (s, n)
      else
        let t : Int := (p / (2 * k + 1) : Nat)
        let s' := if alt && k % 2 == 1 then s - t else s + t
        go fuel (k + 1) (p * num / den) s' (n + 1)
  let (s, n) := go fuel 0 p0 0 0
  let e : Int := 3 * n + 4
  (s - e, s + e)

/-- `e^a` for `|a| ≤ 2^(q-1)` (|value| ≤ 1/2). -/
def expSeries (a : Int) (q : Nat) : Int × Int :=
  ratioSeries (2 ^ q) a.natAbs (fun k => k * 2 ^ q) (a < 0) (q + 8)

/-- `sin a` for `|a| ≤ 2^q` (|value| ≤ 1); odd. -/
def sinSeries (a : Int) (q : Nat) : Int × Int :=
  let r := ratioSeries a.natAbs (a.natAbs * a.natAbs) (fun k => (2 * k) * (2 * k + 1) * 4 ^ q) true (q + 8)
  if a < 0 then (-r.2, -r.1) else r

/-- `cos a` for `|a| ≤ 2^q`; even. -/
def cosSeries (a : Int) (q : Nat) : Int × Int :=
  ratioSeries (2 ^ q) (a.natAbs * a.natAbs) (fun k => (2 * k - 1) * (2 * k) * 4 ^ q) true (q + 8)

/-- `sinh a` for `|a| ≤ 2^q`; odd. -/
def sinhSeries (a : Int) (q : Nat) : Int × Int :=
  let r := ratioSeries a.natAbs (a.natAbs * a.natAbs) (fun k => (2 * k) * (2 * k + 1) * 4 ^ q) false (q + 8)
  if a < 0 then (-r.2, -r.1) else r

/-- `cosh a` for `|a| ≤ 2^q`; even. -/
def coshSeries (a : Int) (q : Nat) : Int × Int :=
  ratioSeries (2 ^ q) (a.natAbs * a.natAbs) (fun k => (2 * k - 1) * (2 * k) * 4 ^ q) false (q + 8)

/-- `atan a` (`hyp = false`) or `atanh a` (`hyp = true`) for `|a| ≤ 2^(q-1)`; odd. -/
def atanSeries (a : Int) (q : Nat) (hyp : Bool) : Int × Int :=
  let r := oddPowerSeries a.natAbs (a.natAbs * a.natAbs) (4 ^ q) (!hyp) (q + 8)
  if a < 0 then (-r.2, -r.1) else r

/-- `atan (1/n)` (`hyp = false`) or `atanh (1/n)` (`hyp = true`) for `n ≥ 2`. -/
def atanInvSeries (n : Nat) (q : Nat) (hyp : Bool) : Int × Int :=
  oddPowerSeries (2 ^ q / n) 1 (n * n) (!hyp) (q + 8)

/-! ## Constants -/

/-- `ln 2 = 2 atanh (1/3)`. -/
def ln2Enc (q : Nat) : Rat × Rat :=
  let (l, h) := atanInvSeries 3 q true
  (atScale (2 * l) q, atScale (2 * h) q)

/-- `π = 16 atan (1/5) - 4 atan (1/239)` (Machin). -/
def piEnc (q : Nat) : Rat × Rat :=
  let (l5, h5) := atanInvSeries 5 q false
  let (l239, h239) := atanInvSeries 239 q false
  (atScale (16 * l5 - 4 * h239) q, atScale (16 * h5 - 4 * l239) q)

/-- `ln 10 = 3 ln 2 + 2 atanh (1/9)` (`10 = 8 · 5/4`, `atanh (1/9) = ln (5/4) / 2`). -/
def ln10Enc (q : Nat) : Rat × Rat :=
  let (l, h) := atanInvSeries 3 q true
  let (l9, h9) := atanInvSeries 9 q true
  (atScale (6 * l + 2 * l9) q, atScale (6 * h + 2 * h9) q)

/-! ## Enclosures of the functions at rational points -/

/-- `e^r` for `r ∈ [rlo, rhi] ⊆ [-1/2, 1/2]` (monotone). -/
def expSmallEnc (rlo rhi : Rat) (q : Nat) : Rat × Rat :=
  (atScale (expSeries (floorAt rlo q) q).1 q, atScale (expSeries (ceilAt rhi q) q).2 q)

/-- `e^c`: `c = k ln 2 + r` with `|r| ≤ 0.35 + ε`, `e^c = 2^k e^r`. -/
def expEnc (c : Rat) (q : Nat) : Rat × Rat :=
  let (l0, h0) := ln2Enc ((log2Approx c).toNat + 64)
  let k : Int := roundInt (c / ((l0 + h0) / 2))
  let (l, h) := ln2Enc (q + (Nat.log2 k.natAbs) + 8)
  let (rlo, rhi) := addI (c, c) (negI (scaleI (k : Rat) (l, h)))
  let (lo, hi) := expSmallEnc rlo rhi q
  (lo * pow2 k, hi * pow2 k)

/-- `e^c` for `c ∈ [clo, chi]` (monotone). -/
def expEncI (clo chi : Rat) (q : Nat) : Rat × Rat := ((expEnc clo q).1, (expEnc chi q).2)

/-- `ln x` for `x > 0`: `x = 2^j m` with `m ∈ [0.707, 1.415]`,
`ln x = j ln 2 + 2 atanh ((m-1)/(m+1))`, `|(m-1)/(m+1)| ≤ 0.172`. Returns `j` and the two parts. -/
def logParts (x : Rat) (q : Nat) : Int × (Rat × Rat) :=
  let j0 := log2Approx x
  let m0 := x * pow2 (-j0)
  let (j, m) :=
    if m0 > mkRat 14143 10000 then (j0 + 1, m0 / 2)
    else if m0 < mkRat 7071 10000 then (j0 - 1, m0 * 2)
    else (j0, m0)
  let z := (m - 1) / (m + 1)
  let a := (atScale (atanSeries (floorAt z q) q true).1 q, atScale (atanSeries (ceilAt z q) q true).2 q)
  (j, scaleI 2 a)

/-- `ln x` for `x > 0`. -/
def logEnc (x : Rat) (q : Nat) : Rat × Rat :=
  let (j, a) := logParts x (q + 4)
  addI (scaleI (j : Rat) (ln2Enc (q + (Nat.log2 j.natAbs) + 8))) a

/-- `ln x` for `x ∈ [xlo, xhi]`, `xlo > 0` (monotone). -/
def logEncI (xlo xhi : Rat) (q : Nat) : Rat × Rat := ((logEnc xlo q).1, (logEnc xhi q).2)

/-- `atan t` for `t ∈ [tlo, thi] ⊆ [-1/2, 1/2]` (monotone). -/
def atanSmallEnc (tlo thi : Rat) (q : Nat) : Rat × Rat :=
  (atScale (atanSeries (floorAt tlo q) q false).1 q, atScale (atanSeries (ceilAt thi q) q false).2 q)

/-- `atan t` for `t ∈ [0, 1]`: directly for `t ≤ 1/2`, else
`atan t = atan (1/2) + atan ((t - 1/2) / (1 + t/2))` with the second argument in `(0, 1/3]`. -/
def atan01Enc (t : Rat) (q : Nat) : Rat × Rat :=
  if t ≤ mkRat 1 2 then atanSmallEnc t t q
  else
    let u := (t - mkRat 1 2) / (1 + t / 2)
    let (l2, h2) := atanInvSeries 2 q false
    addI (atScale l2 q, atScale h2 q) (atanSmallEnc u u q)

/-- `atan c` for a rational `c`: odd; `atan t = π/2 - atan (1/t)` for `t > 1`. -/
def atanEnc (c : Rat) (q : Nat) : Rat × Rat :=
  let pos (t : Rat) : Rat × Rat :=
    if t > 1 then addI (scaleI (mkRat 1 2) (piEnc (q + 2))) (negI (atan01Enc (1 / t) q))
    else atan01Enc t q
  if c < 0 then negI (pos (-c)) else pos c

/-- `atan c` for `c ∈ [clo, chi]` (monotone). -/
def atanEncI (clo chi : Rat) (q : Nat) : Rat × Rat := ((atanEnc clo q).1, (atanEnc chi q).2)

/-- `√w` for `w ≥ 0`: `⌊√⌊w 4^q⌋⌋ 2^-q ≤ √w ≤ (⌊√⌈w 4^q⌉⌋ + 1) 2^-q`. -/
def sqrtEnc (w : Rat) (q : Nat) : Rat × Rat :=
  let lo := IEEEFloat.natSqrt (floorAt w (2 * q)).toNat
  let hi := IEEEFloat.natSqrt (ceilAt w (2 * q)).toNat + 1
  (atScale lo q, atScale hi q)

/-- Reduce `v` against `π/2`: an `n` with `v - n π/2 ∈ [rlo, rhi]` and `|rlo|, |rhi| ≤ π/4 + ε`. -/
def trigReduce (v : Rat) (q : Nat) : Int × Rat × Rat :=
  let (pl0, ph0) := piEnc ((log2Approx v).toNat + 64)
  let n : Int := roundInt (v * 2 / ((pl0 + ph0) / 2))
  let halfPi := scaleI (mkRat 1 2) (piEnc (q + Nat.log2 n.natAbs + 8))
  let (rlo, rhi) := addI (v, v) (negI (scaleI (n : Rat) halfPi))
  (n, rlo, rhi)

/-- `sin r` for `r ∈ [rlo, rhi] ⊆ [-1, 1]` (increasing there). -/
def sinEncR (rlo rhi : Rat) (q : Nat) : Rat × Rat :=
  (atScale (sinSeries (floorAt rlo q) q).1 q, atScale (sinSeries (ceilAt rhi q) q).2 q)

/-- `cos r` for `r ∈ [rlo, rhi] ⊆ [-1, 1]` (even, decreasing in `|r|`). -/
def cosEncR (rlo rhi : Rat) (q : Nat) : Rat × Rat :=
  let lowAt (a : Int) : Rat := atScale (cosSeries a q).1 q
  let highAt (a : Int) : Rat := atScale (cosSeries a q).2 q
  if rlo ≥ 0 then (lowAt (ceilAt rhi q), highAt (floorAt rlo q))
  else if rhi ≤ 0 then (lowAt (floorAt rlo q), highAt (ceilAt rhi q))
  else (min (lowAt (floorAt rlo q)) (lowAt (ceilAt rhi q)), 1)

/-- `(sin, cos)` of `v` reduced by quadrant `n mod 4`, `r` the reduced interval. -/
def sinCosQuadrant (n : Int) (rlo rhi : Rat) (q : Nat) : (Rat × Rat) × (Rat × Rat) :=
  let s := sinEncR rlo rhi q
  let c := cosEncR rlo rhi q
  match n % 4 with
  | 0 => (s, c)
  | 1 => (c, negI s)
  | 2 => (negI s, negI c)
  | _ => (negI c, s)

/-! ## Rounding -/

/-- The float a rational rounds to (`+0` for 0). -/
def roundRat (fmt : FloatFormat) (rm : RoundingMode) (r : Rat) : IEEEFloat fmt :=
  if r == 0 then IEEEFloat.zero fmt false
  else IEEEFloat.roundExact fmt rm (r < 0) r.num.natAbs r.den 0

/-- Number of precision doublings before giving up (from `precision + 40` bits: past 2^18). -/
def zivFuel : Nat := 13

/-- The correctly rounded value of a real number given by enclosures at increasing precision
(Ziv): the first precision whose enclosure's endpoints round alike. -/
def ziv (fmt : FloatFormat) (rm : RoundingMode) (enc : Nat → Option (Rat × Rat)) : IEEEFloat fmt :=
  let rec go : Nat → Nat → Option (Rat × Rat) → IEEEFloat fmt
    | 0, _, last =>
      match last with
      | some (lo, hi) => roundRat fmt rm ((lo + hi) / 2)
      | none => IEEEFloat.qNaN fmt
    | fuel + 1, q, last =>
      match enc q with
      | some (lo, hi) =>
        let a := roundRat fmt rm lo
        if a == roundRat fmt rm hi then a else go fuel (2 * q) (some (lo, hi))
      | none => go fuel (2 * q) last
  go zivFuel (fmt.precision + 40) none

/-! ## The functions -/

section Functions

variable {fmt : FloatFormat}

/-- The exact value of a finite float. -/
def toRat (x : IEEEFloat fmt) : Rat :=
  if x.isZero then 0
  else
    let (s, m, e) := x.toDyadic
    let v := (m : Rat) * pow2 e
    if s then -v else v

/-- Exponent bounds outside which every result overflows or vanishes: `2^hiT` overflows in every
rounding mode, and every positive value below `2^loT` rounds as `2^(loT - 1)` does. -/
def hiT (fmt : FloatFormat) : Int := fmt.eMax + 2
def loT (fmt : FloatFormat) : Int := fmt.eMin - (fmt.sigBits : Int) - 3

/-- `e^c` rounded, for a rational `c` (`7/10 > ln 2` bounds the fast paths). -/
def expOfRat (fmt : FloatFormat) (rm : RoundingMode) (c : Rat) : IEEEFloat fmt :=
  if c > mkRat 7 10 * hiT fmt then roundRat fmt rm (pow2 (hiT fmt))
  else if c < mkRat 7 10 * loT fmt then roundRat fmt rm (pow2 (loT fmt - 1))
  else ziv fmt rm fun q => some (expEnc c q)

def one (fmt : FloatFormat) : IEEEFloat fmt := roundRat fmt .RNE 1

/-- `exp`. Annex F: `exp(±0) = 1`, `exp(-∞) = +0`, `exp(+∞) = +∞`. -/
def exp (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then (if x.sign then IEEEFloat.zero fmt false else x)
  else if x.isZero then one fmt
  else expOfRat fmt rm (toRat x)

/-- `exp2`: exact at integers. -/
def exp2 (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then (if x.sign then IEEEFloat.zero fmt false else x)
  else if x.isZero then one fmt
  else
    let v := toRat x
    if v > hiT fmt then roundRat fmt rm (pow2 (hiT fmt))
    else if v < loT fmt then roundRat fmt rm (pow2 (loT fmt - 1))
    else if v.den == 1 then roundRat fmt rm (pow2 v.num)
    else
      let k := roundInt v
      let f := v - k
      ziv fmt rm fun q =>
        let (rlo, rhi) := scaleI f (ln2Enc (q + 4))
        let (lo, hi) := expSmallEnc rlo rhi q
        some (lo * pow2 k, hi * pow2 k)

/-- `exp10`: exact at integers (`83/25 < log2 10` bounds the fast paths). -/
def exp10 (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then (if x.sign then IEEEFloat.zero fmt false else x)
  else if x.isZero then one fmt
  else
    let v := toRat x
    if v * mkRat 83 25 > hiT fmt then roundRat fmt rm (pow2 (hiT fmt))
    else if v * mkRat 83 25 < loT fmt then roundRat fmt rm (pow2 (loT fmt - 1))
    else if v.den == 1 then
      if v.num ≥ 0 then IEEEFloat.roundExact fmt rm false (10 ^ v.num.toNat) 1 0
      else IEEEFloat.roundExact fmt rm false 1 (10 ^ (-v.num).toNat) 0
    else
      ziv fmt rm fun q =>
        let (clo, chi) := scaleI v (ln10Enc (q + 20))
        some (expEncI clo chi q)

/-- The special values of the logarithms: `none` for a finite positive operand. Annex F:
`log(±0) = -∞`, `log(x < 0) = NaN`, `log(+∞) = +∞`. -/
def logSpecial (x : IEEEFloat fmt) : Option (IEEEFloat fmt) :=
  if x.isNaN then some x.makeQuiet
  else if x.isZero then some (IEEEFloat.inf fmt true)
  else if x.sign then some (IEEEFloat.qNaN fmt)
  else if x.isInf then some x
  else none

/-- `log` (`log(1) = +0`). -/
def log (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  match logSpecial x with
  | some r => r
  | none =>
    let v := toRat x
    if v == 1 then IEEEFloat.zero fmt false
    else ziv fmt rm fun q => some (logEnc v q)

/-- `log2`: exact at powers of two. -/
def log2 (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  match logSpecial x with
  | some r => r
  | none =>
    let v := toRat x
    let (_, m, e) := x.toDyadic
    if m &&& (m - 1) == 0 then roundRat fmt rm (((Nat.log2 m : Int) + e : Int) : Rat)
    else ziv fmt rm fun q =>
      let (j, a) := logParts v (q + 4)
      (divI a (ln2Enc (q + 8))).map fun i => addI (j, j) i

/-- `log10`: exact at powers of ten. -/
def log10 (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  match logSpecial x with
  | some r => r
  | none =>
    let v := toRat x
    let pow10? : Option Nat :=
      if v.den != 1 || v.num ≤ 0 then none
      else
        let rec strip : Nat → Nat → Nat → Option Nat
          | 0, _, _ => none
          | fuel + 1, n, k => if n == 1 then some k else if n % 10 == 0 then strip fuel (n / 10) (k + 1) else none
        strip (Nat.log2 v.num.toNat + 1) v.num.toNat 0
    match pow10? with
    | some k => roundRat fmt rm (k : Rat)
    | none =>
      ziv fmt rm fun q =>
        let l := logEnc v (q + 4)
        divI l (ln10Enc (q + 8))

/-- `sin`: `sin(±0) = ±0`, `sin(±∞) = NaN`. -/
def sin (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then IEEEFloat.qNaN fmt
  else if x.isZero then x
  else
    let v := toRat x
    ziv fmt rm fun q =>
      let (n, rlo, rhi) := trigReduce v q
      some (sinCosQuadrant n rlo rhi q).1

/-- `cos`: `cos(±0) = 1`, `cos(±∞) = NaN`. -/
def cos (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then IEEEFloat.qNaN fmt
  else if x.isZero then one fmt
  else
    let v := toRat x
    ziv fmt rm fun q =>
      let (n, rlo, rhi) := trigReduce v q
      some (sinCosQuadrant n rlo rhi q).2

/-- `tan`: `tan(±0) = ±0`, `tan(±∞) = NaN`. -/
def tan (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then IEEEFloat.qNaN fmt
  else if x.isZero then x
  else
    let v := toRat x
    ziv fmt rm fun q =>
      let (n, rlo, rhi) := trigReduce v q
      let (s, c) := sinCosQuadrant n rlo rhi q
      divI s c

/-- `sin (π x)` and `cos (π x)`: exact at multiples of 1/2 (`sinpi(±n) = ±0`, `cospi(n + 1/2) = +0`);
`x` is reduced exactly modulo 2 before multiplying by π. -/
def sinCosPi (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt × IEEEFloat fmt :=
  if x.isNaN then (x.makeQuiet, x.makeQuiet)
  else if x.isInf then (IEEEFloat.qNaN fmt, IEEEFloat.qNaN fmt)
  else if x.isZero then (x, one fmt)
  else
    let v := toRat x
    let y := v - 2 * ((v / 2).floor : Rat)          -- in [0, 2)
    let n := roundInt (2 * y)                       -- y = n/2 + t, |t| ≤ 1/4
    let t := y - mkRat n 2
    if t == 0 then
      let signedZero := IEEEFloat.zero fmt x.sign
      let posOne := one fmt
      let negOne := posOne.neg
      match n % 4 with
      | 0 => (signedZero, posOne)
      | 1 => (posOne, IEEEFloat.zero fmt false)
      | 2 => (signedZero, negOne)
      | _ => (negOne, IEEEFloat.zero fmt false)
    else
      let enc (pickSin : Bool) : Nat → Option (Rat × Rat) := fun q =>
        let (rlo, rhi) := scaleI t (piEnc (q + 4))
        let sc := sinCosQuadrant n rlo rhi q
        some (if pickSin then sc.1 else sc.2)
      (ziv fmt rm (enc true), ziv fmt rm (enc false))

/-- `asin`: `asin(±0) = ±0`, NaN outside `[-1, 1]`; `asin v = atan (v / √(1 - v²))`. -/
def asin (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isZero then x
  else
    let v := toRat x
    let a := if v < 0 then -v else v
    if a > 1 || x.isInf then IEEEFloat.qNaN fmt
    else
      let signed (i : Rat × Rat) : Rat × Rat := if v < 0 then negI i else i
      if a == 1 then ziv fmt rm fun q => some (signed (scaleI (mkRat 1 2) (piEnc q)))
      else ziv fmt rm fun q =>
        let (sl, sh) := sqrtEnc (1 - a * a) (q + 4)
        if sl ≤ 0 then none else some (signed (atanEncI (a / sh) (a / sl) q))

/-- `acos`: `acos(1) = +0`, NaN outside `[-1, 1]`; `acos v = 2 atan √((1 - v) / (1 + v))`. -/
def acos (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else
    let v := toRat x
    if x.isInf || v > 1 || v < -1 then IEEEFloat.qNaN fmt
    else if v == 1 then IEEEFloat.zero fmt false
    else if v == -1 then ziv fmt rm fun q => some (piEnc q)
    else ziv fmt rm fun q =>
      let (sl, sh) := sqrtEnc ((1 - v) / (1 + v)) (q + 4)
      some (scaleI 2 (atanEncI sl sh q))

/-- `atan`: `atan(±0) = ±0`, `atan(±∞) = ±π/2`. -/
def atan (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isZero then x
  else if x.isInf then
    ziv fmt rm fun q => some (scaleI (if x.sign then mkRat (-1) 2 else mkRat 1 2) (piEnc q))
  else
    let v := toRat x
    ziv fmt rm fun q => some (atanEnc v q)

/-- `atan2 y x` with the special values of Annex F (F.9.1.4). -/
def atan2 (rm : RoundingMode) (y x : IEEEFloat fmt) : IEEEFloat fmt :=
  let piTimes (c : Rat) : IEEEFloat fmt := ziv fmt rm fun q => some (scaleI c (piEnc (q + 2)))
  let sgn : Rat := if y.sign then -1 else 1
  if y.isNaN then y.makeQuiet
  else if x.isNaN then x.makeQuiet
  else if y.isZero then
    if x.sign then piTimes sgn else y                -- x is -0, negative or -∞: ±π; else ±0
  else if x.isZero then piTimes (sgn * mkRat 1 2)
  else if y.isInf then
    if x.isInf then piTimes (sgn * (if x.sign then mkRat 3 4 else mkRat 1 4))
    else piTimes (sgn * mkRat 1 2)
  else if x.isInf then
    if x.sign then piTimes sgn else IEEEFloat.zero fmt y.sign
  else
    let c := toRat y / toRat x
    if x.sign then
      ziv fmt rm fun q => some (addI (atanEnc c q) (scaleI sgn (piEnc (q + 2))))
    else ziv fmt rm fun q => some (atanEnc c q)

/-- `sinh`: odd; the Taylor series for `|v| < 1`, `(e^v - e^-v)/2` otherwise. -/
def sinh (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf || x.isZero then x
  else
    let v := toRat x
    let a := if v < 0 then -v else v
    let signed (i : Rat × Rat) : Rat × Rat := if v < 0 then negI i else i
    if a > mkRat 7 10 * (hiT fmt + 1) then roundRat fmt rm (if v < 0 then -pow2 (hiT fmt) else pow2 (hiT fmt))
    else if a < 1 then ziv fmt rm fun q =>
      some (signed (atScale (sinhSeries (floorAt a q) q).1 q, atScale (sinhSeries (ceilAt a q) q).2 q))
    else ziv fmt rm fun q =>
      let (ph, pl) := (expEnc a (q + 2), expEnc (-a) (q + 2))
      some (signed ((ph.1 - pl.2) / 2, (ph.2 - pl.1) / 2))

/-- `cosh`: even; `cosh(±0) = 1`, `cosh(±∞) = +∞`. -/
def cosh (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isInf then x.abs
  else if x.isZero then one fmt
  else
    let v := toRat x
    let a := if v < 0 then -v else v
    if a > mkRat 7 10 * (hiT fmt + 1) then roundRat fmt rm (pow2 (hiT fmt))
    else if a < 1 then ziv fmt rm fun q =>
      some (atScale (coshSeries (floorAt a q) q).1 q, atScale (coshSeries (ceilAt a q) q).2 q)
    else ziv fmt rm fun q =>
      let (ph, pl) := (expEnc a (q + 2), expEnc (-a) (q + 2))
      some ((ph.1 + pl.1) / 2, (ph.2 + pl.2) / 2)

/-- `tanh`: odd; `tanh(±∞) = ±1`. For `|v| ≥ precision + 4`, `1 - tanh |v| < 2^-(precision+1)`:
the value rounds as `1 - 2^-(2 precision + 8)` does. -/
def tanh (rm : RoundingMode) (x : IEEEFloat fmt) : IEEEFloat fmt :=
  if x.isNaN then x.makeQuiet
  else if x.isZero then x
  else if x.isInf then (if x.sign then (one fmt).neg else one fmt)
  else
    let v := toRat x
    let a := if v < 0 then -v else v
    let signed (i : Rat × Rat) : Rat × Rat := if v < 0 then negI i else i
    if a ≥ ((fmt.precision + 4 : Nat) : Rat) then
      let r := 1 - pow2 (-(2 * fmt.precision + 8 : Nat))
      roundRat fmt rm (if v < 0 then -r else r)
    else if a < mkRat 1 2 then ziv fmt rm fun q =>
      let s := (atScale (sinhSeries (floorAt a q) q).1 q, atScale (sinhSeries (ceilAt a q) q).2 q)
      let c := (atScale (coshSeries (floorAt a q) q).1 q, atScale (coshSeries (ceilAt a q) q).2 q)
      (divI s c).map signed
    else ziv fmt rm fun q =>
      -- tanh a = (e^(2a) - 1) / (e^(2a) + 1), increasing in e^(2a)
      let (el, eh) := expEnc (2 * a) (q + 4)
      some (signed ((el - 1) / (el + 1), (eh - 1) / (eh + 1)))

/-! ### `pow` -/

/-- The exponent operand of `pow`, classified. -/
inductive PowExp where
  | nan (signaling : Bool)
  | inf (neg : Bool)
  | zero
  | finite (v : Rat)

def PowExp.ofFloat (y : IEEEFloat fmt) : PowExp :=
  if y.isNaN then .nan y.isSNaN
  else if y.isInf then .inf y.sign
  else if y.isZero then .zero
  else .finite (toRat y)

/-- `m · 2^e` (`m` odd) has an exact `2^k`-th root: the root's `(m', e')`. -/
def perfectRoot (m : Nat) (e : Int) (k : Nat) : Option (Nat × Int) :=
  let rec go : Nat → Nat → Nat → Int → Option (Nat × Int)
    | 0, _, _, _ => none
    | fuel + 1, k, m, e =>
      if k == 0 then some (m, e)
      else if m == 1 then
        if e % (2 ^ k : Nat) == 0 then some (1, e / (2 ^ k : Nat)) else none
      else
        let s := IEEEFloat.natSqrt m
        if s * s == m && e % 2 == 0 then go fuel (k - 1) s (e / 2) else none
  go 130 k m e

/-- Bits allowed for an exact power `m^n` before the value is known not to be a rounding
boundary (an odd part this large is neither a float nor a midpoint). -/
def exactPowBits : Nat := 1 <<< 16

/-- `a^b` rounded, for rationals `a > 0` (a finite float, `a ≠ 1`) and `b ≠ 0` (a finite float),
negated when `neg`. -/
def powPos (fmt : FloatFormat) (rm : RoundingMode) (neg : Bool) (a b : Rat) : IEEEFloat fmt :=
  let signed (r : Rat) : Rat := if neg then -r else r
  let signedI (i : Rat × Rat) : Rat × Rat := if neg then negI i else i
  -- `b ln a`, to decide overflow and underflow first (relative error below 2^-100)
  let c0 := scaleI b (logEnc a (2 * fmt.precision + 160 + (Int.natAbs (log2Approx a))))
  if c0.1 > mkRat 7 10 * hiT fmt then roundRat fmt rm (signed (pow2 (hiT fmt)))
  else if c0.2 < mkRat 7 10 * loT fmt then roundRat fmt rm (signed (pow2 (loT fmt - 1)))
  else
    -- `a = m 2^e` (m odd), `b = n / 2^k` (n odd or k = 0); both are dyadic
    let rec oddPart : Nat → Nat → Int → Nat × Int
      | 0, m, e => (m, e)
      | fuel + 1, m, e => if m % 2 == 0 && m != 0 then oddPart fuel (m / 2) (e + 1) else (m, e)
    let (m, e) :=
      if a.den == 1 then oddPart (Nat.log2 a.num.toNat + 1) a.num.toNat 0
      else (a.num.toNat, -(Nat.log2 a.den : Int))     -- den = 2^(log2 den), num odd
    let k : Nat := Nat.log2 b.den
    let n : Int := b.num
    let exact? : Option Rat :=
      match perfectRoot m e k with
      | some (m', e') =>
        if m' == 1 then some (pow2 (e' * n))
        else if n.natAbs * (Nat.log2 m' + 1) ≤ exactPowBits then
          let mp : Rat := ((m' ^ n.natAbs : Nat) : Rat)
          some ((if n ≥ 0 then mp else 1 / mp) * pow2 (e' * n))
        else none
      | none => none
    match exact? with
    | some r => roundRat fmt rm (signed r)
    | none =>
      ziv fmt rm fun q =>
        let (clo, chi) := scaleI b (logEnc a (q + Nat.log2 b.num.natAbs + 24))
        some (signedI (expEncI clo chi q))

/-- `pow x y` with the special values of Annex F (F.9.4.4). `pow(x, ±0) = 1` and `pow(+1, y) = 1`
even for a NaN operand; LangRef lets a signaling NaN there act as a quiet one or as a NaN:
`snanQuiet` picks. -/
def powCore (rm : RoundingMode) (snanQuiet : Bool) (x : IEEEFloat fmt) (y : PowExp) : IEEEFloat fmt :=
  let isOddInt (v : Rat) : Bool := v.den == 1 && v.num % 2 != 0
  let isInt (v : Rat) : Bool := v.den == 1
  let nanOf (z : IEEEFloat fmt) : IEEEFloat fmt := z.makeQuiet
  match y with
  | .zero => if x.isSNaN && !snanQuiet then nanOf x else one fmt
  | y =>
    let xv := toRat x
    if !x.isNaN && !x.isInf && xv == 1 then
      match y with
      | .nan true => if snanQuiet then one fmt else IEEEFloat.qNaN fmt
      | _ => one fmt
    else if x.isNaN then nanOf x
    else match y with
    | .nan _ => IEEEFloat.qNaN fmt
    | .zero => one fmt
    | .inf yneg =>
      if x.isInf then
        if yneg then IEEEFloat.zero fmt false else IEEEFloat.inf fmt false
      else
        let ax := if xv < 0 then -xv else xv
        if ax == 1 then one fmt                      -- pow(-1, ±∞) = 1
        else if (ax < 1) == yneg then IEEEFloat.inf fmt false else IEEEFloat.zero fmt false
    | .finite yv =>
      let odd := isOddInt yv
      if x.isZero then
        if yv < 0 then IEEEFloat.inf fmt (odd && x.sign)
        else IEEEFloat.zero fmt (odd && x.sign)
      else if x.isInf then
        if x.sign then
          if yv < 0 then IEEEFloat.zero fmt odd else IEEEFloat.inf fmt odd
        else if yv < 0 then IEEEFloat.zero fmt false else x
      else if xv < 0 && !isInt yv then IEEEFloat.qNaN fmt
      else
        let ax := if xv < 0 then -xv else xv
        let neg := xv < 0 && odd
        if ax == 1 then (if neg then (one fmt).neg else one fmt)
        else powPos fmt rm neg ax yv

/-- `pow`. -/
def pow (rm : RoundingMode) (snanQuiet : Bool) (x y : IEEEFloat fmt) : IEEEFloat fmt :=
  powCore rm snanQuiet x (PowExp.ofFloat y)

/-- `powi x n`, correctly rounded (`powi(x, 0) = 1`, a signaling NaN `x` as for `pow`). -/
def powi (rm : RoundingMode) (snanQuiet : Bool) (x : IEEEFloat fmt) (n : Int) : IEEEFloat fmt :=
  powCore rm snanQuiet x (if n == 0 then .zero else .finite n)

/-- compiler-rt's `__powi*f2`: square-and-multiply, one rounding per product, then `1 / r` for a
negative exponent. -/
def powiSquareMultiply (rm : RoundingMode) (x : IEEEFloat fmt) (n : Int) : IEEEFloat fmt :=
  let rec go : Nat → IEEEFloat fmt → IEEEFloat fmt → Nat → IEEEFloat fmt
    | 0, _, r, _ => r
    | fuel + 1, a, r, b =>
      let r' := if b % 2 == 1 then IEEEFloat.mul rm r a else r
      let b' := b / 2
      if b' == 0 then r' else go fuel (IEEEFloat.mul rm a a) r' b'
  let r := go 64 x (one fmt) n.natAbs
  if n < 0 then IEEEFloat.div rm (one fmt) r else r

end Functions

end MathLib
end LeanNanoLlvm
