import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# `llvm_disprove` Choices, Oracles & Globals Regressions (`difftest/BUGS.md`)

`undef`, candidate oracles, globals (`moduleMem`), `OracleRun` for nondeterministic sources,
and `Config.Avoids` for value choices (`freeze`).
-/

namespace LeanNanoLlvm.Tests.Refinement.DisproveChoices

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `undef`, other oracles, any return type

`⊒[SemanticsConfig.withUndef]` makes `undef` a nondeterministic value (Alive2's model; the campaign
uses it for pairs that mention `undef`). A target choice is existential: the refutation runs the
target with whichever candidate oracle (`searchOracle`) exhibits a behaviour the source lacks. -/

/-- Case `0019f0c0dcdd22da`: with the default oracle the target's `undef` is 0 and the target
returns what the source does; with another oracle it returns 1, which the source cannot. -/
example : ¬ ([llvm-definition|
      define i1 @f(i4 %x) {
      entry:
        %s = ashr exact i4 %x, 1
        %c = icmp slt i4 %s, 0
        ret i1 %c
      }
    ] ⊒[SemanticsConfig.withUndef] [llvm-definition|
      define i1 @f(i4 %x) {
      entry:
        %s = ashr exact i4 %x, 1
        %c = icmp slt i4 %s, undef
        ret i1 %c
      }
    ]) := by llvm_disprove [.bv 4 (.value 0#4)]

/-- Case `002c816abcfcbb47`: `fcmp` of a denormal under the default (`ieee`) denormal mode makes no
choice (the input is never flushed), so the source is certified by execution. -/
theorem fcmp_denormal_makes_no_choice : ¬ ([llvm-definition|
      define i1 @f(float %x) {
      entry:
        %cmp1 = fcmp olt float %x, 0x3800000000000000
        %cmp2 = fcmp ogt float %x, 0xB800000000000000
        %cond = and i1 %cmp1, %cmp2
        ret i1 %cond
      }
    ] ⊒ [llvm-definition|
      define i1 @f(float %x) {
      entry:
        ret i1 poison
      }
    ]) := by llvm_disprove [.float .float (.value (IEEEFloat.ofNatBits 3))]

/-- A vector result (compared by `notRefinesB`, no quoting). -/
theorem vector_result : ¬ ([llvm-definition|
      define <2 x i8> @f(<2 x i8> %x) {
      entry:
        %y = add <2 x i8> %x, <i8 1, i8 1>
        ret <2 x i8> %y
      }
    ] ⊒ [llvm-definition|
      define <2 x i8> @f(<2 x i8> %x) {
      entry:
        %y = add <2 x i8> %x, <i8 1, i8 2>
        ret <2 x i8> %y
      }
    ]) := by llvm_disprove [.vector (.int 8) [.bv 8 (.value 0#8), .bv 8 (.value 0#8)]]

/-! ### Globals: the witness's initial memory is the module's (`moduleMem`) -/

def globalModule : AST.TopLevel := [llvm|
  @g = constant i32 5, align 4
]

/-- On empty memory `@g` is unknown (a static error on both sides); in the module's memory it
holds 5, which the target does not return. -/
theorem global_read_in_module_memory : ¬ ([llvm-definition|
    define i32 @f() {
    entry:
      %v = load i32, ptr @g, align 4
      ret i32 %v
    }
    ] ⊒ [llvm-definition|
    define i32 @f() {
    entry:
      ret i32 6
    }
    ]) := by llvm_disprove [] (module := globalModule)

/-! ### Sources that take choices: every run, for every oracle (`OracleRun`) -/

/-- The source's `fsub` of a NaN chooses the result's payload and sign (`nanPropagate`), so its
runs differ; every one returns a NaN, which poison does not refine. Certified with the oracle
sequence a free variable (`Config.IsRefinedBy.not_of_oracleRun`). -/
theorem fsub_nan_choices_vs_poison : ¬ ([llvm-definition|
    define half @f(half %x) {
    entry:
      %a = fsub half 0.0, %x
      ret half %a
    }
    ] ⊒ [llvm-definition|
    define half @f(half %x) {
    entry:
      ret half poison
    }
    ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

set_option maxHeartbeats 0 in
/-- With `nofpclass(snan)` on the return, whether a run returns poison depends on the payload
chosen, so the free-oracle check does not decide; the certificate is rejected, not forged.
(The failed attempts' heartbeats count against the declaration, hence no limit.) -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define nofpclass(1) half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        ret half %a
      }
      ] ⊒ [llvm-definition|
      define half @f(half %x) {
      entry:
        ret half poison
      }
      ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7D00))]
  trivial

/-- `@G16 = external constant [10 x i16]` (no initializer). -/
def externalGlobalModule : AST.TopLevel :=
  ⟨[.global { name := .name "G16", ty := .array 10 (.int 16), isConstant := true }]⟩

/-- Case `02c5aaf97308945a`: an external global's initial contents are any; Alive2's counterexample
fills `@G16` with 74 (`i16`, so the bytes `[74, 0]` repeated), where the two comparisons differ. -/
theorem external_global_any_contents : ¬ ([llvm-definition|
    define i1 @f(i16 %X) {
    entry:
      %P = getelementptr inbounds [10 x i16], ptr @G16, i32 0, i16 %X
      %Q = load i16, ptr %P, align 2
      %R = icmp sle i16 %Q, 73
      ret i1 %R
    }
    ] ⊒ [llvm-definition|
    define i1 @f(i16 %X) {
    entry:
      %P = getelementptr inbounds [10 x i16], ptr @G16, i32 0, i16 %X
      %Q = load i16, ptr %P, align 2
      %R = icmp sle i16 %Q, 74
      ret i1 %R
    }
    ]) := by
  llvm_disprove [.bv 16 (.value 0#16)] (module := externalGlobalModule) (globals := [("G16", [74, 0])])

/-- Value choices in the source (`Config.Avoids`): every value of the `freeze` makes `x | 1`,
which is never 0, so the target's `0` refutes the refinement. The source is stepped for every
choice by symbolic execution, and the leaf (`¬ x ||| 1 = 0`) is closed by a standard closer. -/
theorem avoids_freeze_or : ¬ ([llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        %x = freeze i8 poison
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i1 %c) {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove [.bv 1 (.value 1#1)]

end LeanNanoLlvm.Tests.Refinement.DisproveChoices
