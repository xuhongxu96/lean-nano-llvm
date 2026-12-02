import LeanNanoLlvm.Util.MathLib

/-!
# Correctly rounded libm functions (`LeanNanoLlvm.MathLib`)

Spot checks against correctly rounded values (cross-checked during development against mpmath at
adaptive precision, bit for bit, on random operands in half, single, double and binary128 and in
all five rounding modes): ordinary values, directed rounding where the exact value is just off a
float (tiny and huge operands), exact cases, and C99 Annex F special values.
-/

namespace Tests.MathLib

open LeanNanoLlvm

private def D (b : Nat) : IEEEFloat .double := IEEEFloat.ofNatBits b
private def F (b : Nat) : IEEEFloat .single := IEEEFloat.ofNatBits b
private def bits {fmt : FloatFormat} (x : IEEEFloat fmt) : Nat := x.bits.toNat

-- ordinary values: sin 1, cos 1, tan 1, exp 1, exp -1, log 2, log10 2, atan 1, asin 0.5, acos -1,
-- sinh 1, tanh 0.5, 1.5^2.5, atan2(1, -1)
#guard bits (MathLib.sin .RNE (D 0x3FF0000000000000)) == 0x3FEAED548F090CEE
#guard bits (MathLib.cos .RNE (D 0x3FF0000000000000)) == 0x3FE14A280FB5068C
#guard bits (MathLib.tan .RNE (D 0x3FF0000000000000)) == 0x3FF8EB245CBEE3A6
#guard bits (MathLib.exp .RNE (D 0x3FF0000000000000)) == 0x4005BF0A8B145769
#guard bits (MathLib.exp .RNE (D 0xBFF0000000000000)) == 0x3FD78B56362CEF38
#guard bits (MathLib.log .RNE (D 0x4000000000000000)) == 0x3FE62E42FEFA39EF
#guard bits (MathLib.log10 .RNE (D 0x4000000000000000)) == 0x3FD34413509F79FF
#guard bits (MathLib.atan .RNE (D 0x3FF0000000000000)) == 0x3FE921FB54442D18
#guard bits (MathLib.asin .RNE (D 0x3FE0000000000000)) == 0x3FE0C152382D7366
#guard bits (MathLib.acos .RNE (D 0xBFF0000000000000)) == 0x400921FB54442D18
#guard bits (MathLib.sinh .RNE (D 0x3FF0000000000000)) == 0x3FF2CD9FC44EB982
#guard bits (MathLib.tanh .RNE (D 0x3FE0000000000000)) == 0x3FDD9353D7568AF3
#guard bits (MathLib.pow .RNE true (D 0x3FF8000000000000) (D 0x4004000000000000)) == 0x40060B9FD68A4554
#guard bits (MathLib.atan2 .RNE (D 0x3FF0000000000000) (D 0xBFF0000000000000)) == 0x4002D97C7F3321D2

-- directed rounding where the value is just below a float: sin 2^-30 < 2^-30, tanh 20 < 1
#guard bits (MathLib.sin .RNE (D 0x3E10000000000000)) == 0x3E10000000000000
#guard bits (MathLib.sin .RTZ (D 0x3E10000000000000)) == 0x3E0FFFFFFFFFFFFF
#guard bits (MathLib.sin .RTP (D 0x3E10000000000000)) == 0x3E10000000000000
#guard bits (MathLib.tanh .RNE (D 0x4034000000000000)) == 0x3FF0000000000000
#guard bits (MathLib.tanh .RTZ (D 0x4034000000000000)) == 0x3FEFFFFFFFFFFFFF
-- overflow and underflow: exp 1000, exp -1000
#guard bits (MathLib.exp .RNE (D 0x408F400000000000)) == 0x7FF0000000000000
#guard bits (MathLib.exp .RTZ (D 0x408F400000000000)) == 0x7FEFFFFFFFFFFFFF
#guard bits (MathLib.exp .RNE (D 0xC08F400000000000)) == 0
#guard bits (MathLib.exp .RTP (D 0xC08F400000000000)) == 1

-- exact cases: log2 8 = 3, exp2 -3 = 0.125, exp10 -1 = 0.1 rounded, log10 1000 = 3, 9^0.5 = 3,
-- (1/4)^1.5 = 1/8, 2^-1074, (-2)^3 = -8; float: exp2 10 = 1024
#guard bits (MathLib.log2 .RNE (D 0x4020000000000000)) == 0x4008000000000000
#guard bits (MathLib.exp2 .RNE (D 0xC008000000000000)) == 0x3FC0000000000000
#guard bits (MathLib.exp10 .RNE (D 0xBFF0000000000000)) == 0x3FB999999999999A
#guard bits (MathLib.log10 .RNE (D 0x408F400000000000)) == 0x4008000000000000
#guard bits (MathLib.pow .RNE true (D 0x4022000000000000) (D 0x3FE0000000000000)) == 0x4008000000000000
#guard bits (MathLib.pow .RNE true (D 0x3FD0000000000000) (D 0x3FF8000000000000)) == 0x3FC0000000000000
#guard bits (MathLib.pow .RNE true (D 0x4000000000000000) (D 0xC090C80000000000)) == 1
#guard bits (MathLib.pow .RNE true (D 0xC000000000000000) (D 0x4008000000000000)) == 0xC020000000000000
#guard bits (MathLib.exp2 .RNE (F 0x41200000)) == 0x44800000

-- Annex F special values
#guard bits (MathLib.pow .RNE true (D 0x7FF8000000000000) (D 0)) == 0x3FF0000000000000        -- pow(NaN, 0) = 1
#guard bits (MathLib.pow .RNE true (D 0x3FF0000000000000) (D 0x7FF8000000000000)) == 0x3FF0000000000000  -- pow(1, NaN) = 1
#guard (MathLib.pow .RNE false (D 0x7FF0000000000001) (D 0)).isNaN                           -- pow(sNaN, 0) may be NaN
#guard bits (MathLib.pow .RNE true (D 0x8000000000000000) (D 0xC008000000000000)) == 0xFFF0000000000000  -- pow(-0, -3) = -∞
#guard bits (MathLib.pow .RNE true (D 0xBFF0000000000000) (D 0x7FF0000000000000)) == 0x3FF0000000000000  -- pow(-1, ∞) = 1
#guard bits (MathLib.pow .RNE true (D 0xFFF0000000000000) (D 0x4008000000000000)) == 0xFFF0000000000000  -- pow(-∞, 3) = -∞
#guard (MathLib.pow .RNE true (D 0xC020000000000000) (D 0x3FD5555555555555)).isNaN          -- pow(-8, 1/3) = NaN
#guard bits (MathLib.log .RNE (D 0x8000000000000000)) == 0xFFF0000000000000                 -- log(-0) = -∞
#guard (MathLib.log .RNE (D 0xBFF0000000000000)).isNaN                                      -- log(-1) = NaN
#guard bits (MathLib.log .RNE (D 0x3FF0000000000000)) == 0                                  -- log(1) = +0
#guard bits (MathLib.atan2 .RNE (D 0x8000000000000000) (D 0x8000000000000000)) == 0xC00921FB54442D18  -- atan2(-0, -0) = -π
#guard bits (MathLib.atan2 .RNE (D 0x7FF0000000000000) (D 0xFFF0000000000000)) == 0x4002D97C7F3321D2  -- atan2(∞, -∞) = 3π/4
#guard bits (MathLib.sinh .RNE (D 0xFFF0000000000000)) == 0xFFF0000000000000                -- sinh(-∞) = -∞
#guard (MathLib.sin .RNE (D 0x7FF0000000000000)).isNaN                                      -- sin(∞) = NaN

-- sinpi/cospi exact at multiples of 1/2: sinpi(-1) = -0, cospi(0.5) = +0, sinpi(1.5) = -1
#guard bits (MathLib.sinCosPi .RNE (D 0xBFF0000000000000)).1 == 0x8000000000000000
#guard bits (MathLib.sinCosPi .RNE (D 0x3FE0000000000000)).2 == 0
#guard bits (MathLib.sinCosPi .RNE (D 0x3FF8000000000000)).1 == 0xBFF0000000000000

-- powi: correctly rounded vs compiler-rt's square-and-multiply (both exact here)
#guard bits (MathLib.powi .RNE true (D 0x4000000000000000) (-3)) == 0x3FC0000000000000
#guard bits (MathLib.powiSquareMultiply .RNE (D 0x4000000000000000) (-3)) == 0x3FC0000000000000

end Tests.MathLib
