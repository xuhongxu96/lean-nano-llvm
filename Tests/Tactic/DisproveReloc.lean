import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Disprove/Stepper` (Relocation, OracleRun, Events, and Avoids)

Focused unit tests exercising the `RelocRun`/`RelocRunE`, `OracleRun`/`OracleRunE`, evented
target/source, and `Config.Avoids` paths in `LeanNanoLlvm/Tactic/Disprove/Stepper.lean`.
-/

namespace LeanNanoLlvm.Tests.Tactic.DisproveReloc

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

private def extEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i32 @ext(i32)]]⟩ .alive2

/-! ### Relocation (`RelocRun` & `RelocRunE`) -/

/-- `alloca` + `getelementptr` + `store` + `load` + `icmp` (vs null and within one object). -/
theorem reloc_gep_store_load_icmp : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %a = alloca [2 x i32], align 4
        %p = getelementptr inbounds [2 x i32], ptr %a, i64 0, i64 1
        store i32 %x, ptr %p, align 4
        %c = icmp eq ptr %a, null
        %d = icmp ult ptr %a, %p
        %v = load i32, ptr %p, align 4
        %r = select i1 %d, i32 %v, i32 0
        %r2 = select i1 %c, i32 99, i32 %r
        ret i32 %r2
      }
    ] ⊒ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %y = add i32 %x, 1
        ret i32 %y
      }
    ]) := by
  llvm_disprove [.bv 32 (.value 5#32)]

/-- `icmpFar` on disjoint `alloca` objects with negative offsets. -/
theorem reloc_icmp_disjoint_objects : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8, i32 4, align 1
        %b = alloca i8, i32 4, align 1
        %pa = getelementptr i8, ptr %a, i64 -3
        %pb = getelementptr i8, ptr %b, i64 -2
        %c = icmp ne ptr %pa, %pb
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 false
      }
    ]) := by
  llvm_disprove []

/-- `alloca` on source vs target `.ub` (`not_of_relocRun_ub`). -/
theorem reloc_target_ub : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %a = alloca i8, align 1
        store i8 1, ptr %a, align 1
        %v = load i8, ptr %a, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %r = sdiv i8 1, 0
        ret i8 %r
      }
    ]) := by
  llvm_disprove []

/-- Placement-dependent pointer comparison fails relocation cleanly. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i1 @f() {
      entry:
        %a = alloca i8
        %b = alloca i8
        %p = getelementptr i8, ptr %a, i64 1
        %c = icmp eq ptr %p, %b
        ret i1 %c
      }
    ] ⊒ [llvm-definition|
      define i1 @f() {
      entry:
        ret i1 1
      }
    ]) := by llvm_disprove []
  trivial

/-- `alloca` + external call (`RelocRunE`, dropped call on target). -/
theorem reloc_call_dropped : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %p = alloca i32, align 4
        store i32 %x, ptr %p, align 4
        %v = load i32, ptr %p, align 4
        %r = call i32 @ext(i32 %v)
        ret i32 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 0
      }
    ]) := by
  llvm_disprove [.bv 32 (.value 7#32)]

/-- `alloca` + external call vs target `.ub` after an event (`abortsEvented` + `RelocRunE`). -/
theorem reloc_target_ub_after_event : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %p = alloca i32, align 4
        store i32 %x, ptr %p, align 4
        %v = load i32, ptr %p, align 4
        %r = call i32 @ext(i32 %v)
        ret i32 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ]) := by
  llvm_disprove [.bv 32 (.value 7#32)]

/-- Source aborts after an event whose prefix differs from target's trace (`RelocRunE` abort). -/
theorem reloc_source_aborts_after_event : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 1)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 2)
        ret i32 0
      }
    ]) := by
  llvm_disprove []

/-- Target adds an event (`evented` target, silent source). -/
theorem target_adds_event : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        ret i32 0
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 0
      }
    ]) := by
  llvm_disprove [.bv 32 (.value 7#32)]

/-- Both sides make the same event, then return different values (`RelocRunE` same-trace). -/
theorem same_event_different_values : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 %x
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 %r
      }
    ]) := by
  llvm_disprove [.bv 32 (.value 7#32)]

/-- Evented runs that agree cannot be refuted (choice-free evented source failure path). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f(i32 %x) {
      entry:
        %r = call i32 @ext(i32 %x)
        ret i32 %r
      }
    ]) := by llvm_disprove [.bv 32 (.value 7#32)]
  trivial

/-! ### `OracleRun` & `undef` candidate oracles -/

/-- Target `undef` requires a non-default candidate oracle (`searchOracle`). -/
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
    ]) := by
  llvm_disprove [.bv 4 (.value 0#4)]

/-- Nondeterministic NaN propagation on source (`OracleRun`, halted vs poison). -/
theorem oracle_nan_vs_poison : ¬ ([llvm-definition|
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
    ]) := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

/-- Nondeterministic NaN propagation on source vs target `.ub` (`OracleRun`, ub target). -/
theorem oracle_nan_vs_target_ub : ¬ ([llvm-definition|
      define half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        ret half %a
      }
    ] ⊒ [llvm-definition|
      define half @f(half %x) {
      entry:
        %u = sdiv i8 1, 0
        ret half %x
      }
    ]) := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

/-- Nondeterministic NaN propagation on source + external call (`OracleRunE`). -/
theorem oracle_nan_and_call : ¬ ([llvm-definition|
      define half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        %r = call i32 @ext(i32 1)
        ret half %a
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define half @f(half %x) {
      entry:
        ret half poison
      }
    ]) := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

/-! ### `Config.Avoids` (`attemptAvoids`, `runAvoidsRest`, `leaveGoals`) -/

/-- `freeze poison` + `switch` exercises `Avoids` stepping and clean failure when switch isn't split. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        switch i8 %x, label %dflt [i8 0, label %z]
      z:
        ret i8 1
      dflt:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-- `freeze poison` on source vs target `.ub` (`Avoids` ub path). -/
theorem avoids_freeze_poison_vs_target_ub : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ]) := by
  llvm_disprove []

/-- `freeze poison` + external call on source (`evented` + `Avoids` failure path). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %x = freeze i32 poison
        %r = call i32 @ext(i32 %x)
        ret i32 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 0
      }
    ]) := by llvm_disprove []
  trivial

set_option llvm_disprove.leaveGoals true in
/-- `llvm_disprove.leaveGoals` leaves the remaining `Avoids` goal open when closers fail. -/
theorem avoids_goal_left_open : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove []

end LeanNanoLlvm.Tests.Tactic.DisproveReloc
