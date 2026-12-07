import LeanNanoLlvm.Tactic.Disprove
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Disprove/Stepper` (Quoting, Static Errors, Loops, Events, and Edge Cases)

Focused unit tests exercising remaining branches in `LeanNanoLlvm/Tactic/Disprove/Stepper.lean`.
-/

namespace LeanNanoLlvm.Tests.Tactic.DisproveStepper

open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

private def extEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare i32 @ext(i32)]]⟩ .alive2

private def smallStepEnv : RefinementEnv :=
  { cfg := { SemanticsConfig.alive2 with maxSteps := 10 } }

/-! ### Direct helper tests (`quoteRegisterValue`, `quoteTraceEvent?`, `quoteTrace?`) -/

#guard (quoteRegisterValue (.float .half (.value ⟨0#16⟩))).isApp
#guard (quoteRegisterValue (.float .bfloat (.value ⟨0#16⟩))).isApp
#guard (quoteRegisterValue (.float .float (.value ⟨0#32⟩))).isApp
#guard (quoteRegisterValue (.float .double (.value ⟨0#64⟩))).isApp
#guard (quoteRegisterValue (.float .x86_fp80 (.value ⟨0#80⟩))).isApp
#guard (quoteRegisterValue (.float .fp128 (.value ⟨0#128⟩))).isApp
#guard (quoteRegisterValue (.float .ppc_fp128 (.value ⟨0#128⟩))).isApp
#guard (quoteRegisterValue (.float .float .poison)).isApp
#guard (quoteRegisterValue .void).isConst

#guard (quoteTrace? [.externalCall "f" [.bv 8 (.value 1#8), .float .float (.value ⟨0#32⟩)]
  { objs := [], views := [none] }]).isSome
#guard (quoteTrace? [.externalCall "f" [.ptr 0 .poison] { objs := [], views := [] }]).isNone
#guard (quoteTrace? [.volatileLoad 0 1 #[]]).isNone

/-! ### Explicit `Definition.IsRefinedBy` goal & named definitions (`extractNotDefRefines`, `dsimp`) -/

private def namedSrc : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    ret i8 1
  }
]

private def namedTgt : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    ret i8 2
  }
]

example : ¬ Definition.IsRefinedBy namedSrc namedTgt := by
  llvm_disprove []

/-! ### Static error on source (`not_of_static_halted`, `not_of_static_ub`) -/

/-- Source hits a static error (unknown global) while target halts (`not_of_static_halted`). -/
theorem static_error_vs_halted : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @missing_global, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove []

/-- Source hits a static error while target hits `.ub` (`not_of_static_ub`). -/
theorem static_error_vs_ub : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @missing_global, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ]) := by
  llvm_disprove []

/-! ### Source `.ub`, target static error, and non-terminating loops -/

/-- Source hits `.ub`: cannot refute (`fail_if_success`). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-- Target hits a static error: target cannot be certified (`fail_if_success`). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @missing_global, align 1
        ret i8 %v
      }
    ]) := by llvm_disprove []
  trivial

/-- Non-terminating target hits `runCounting` fuel=0 (`fail_if_success`). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] ⊒⟨smallStepEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        br label %entry
      }
    ]) := by llvm_disprove []
  trivial

/-- Non-terminating source hits `runSourceDet` and `classifyRelocRun` fuel limits (`fail_if_success`). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        br label %entry
      }
    ] ⊒⟨smallStepEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-- Non-terminating allocating source hits `classifyRelocRun` fuel limit (`fail_if_success`). -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %a = alloca i8, align 1
        br label %loop
      loop:
        br label %loop
      }
    ] ⊒⟨smallStepEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-! ### Evented `RelocRunE` aborts, `OracleRunE`, and evented `Avoids` -/

/-- Source allocates, emits event, then aborts; target emits a different event and aborts (`tgtBehaviour_aborts`). -/
theorem alloca_event_abort_vs_other_event : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32, align 4
        store i32 1, ptr %a, align 4
        %v = load i32, ptr %a, align 4
        %r = call i32 @ext(i32 %v)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 2)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ]) := by
  llvm_disprove []

/-- Source emits event then aborts; silent target halts (`tgtBehaviour_terminates` nil trace). -/
theorem event_abort_vs_silent_halt : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32, align 4
        %r = call i32 @ext(i32 1)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 0
      }
    ]) := by
  llvm_disprove []

/-- Source emits event then aborts; silent target aborts (`tgtBehaviour_aborts` nil trace). -/
theorem event_abort_vs_silent_abort : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %a = alloca i32, align 4
        %r = call i32 @ext(i32 1)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ]) := by
  llvm_disprove []

/-- Source emits event then aborts, and target's events start with source's: cannot refute. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 1)
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 1)
        ret i32 0
      }
    ]) := by llvm_disprove []
  trivial

/-- Source with choice (`fsub` NaN) + event vs evented target (`OracleRunE` `evented`). -/
theorem nan_choice_event_vs_evented : ¬ ([llvm-definition|
      define half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        %r = call i32 @ext(i32 1)
        ret half %a
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define half @f(half %x) {
      entry:
        %r = call i32 @ext(i32 2)
        ret half poison
      }
    ]) := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

/-- Source with choice (`fsub` NaN) + event vs aborting evented target (`OracleRunE` `abortsEvented`). -/
theorem nan_choice_event_vs_evented_abort : ¬ ([llvm-definition|
      define half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        %r = call i32 @ext(i32 1)
        ret half %a
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define half @f(half %x) {
      entry:
        %r = call i32 @ext(i32 2)
        %u = sdiv i32 1, 0
        ret half poison
      }
    ]) := by
  llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]

/-- Evented target vs `freeze poison` source exercises `attemptAvoids` `.evented` branch. -/
theorem freeze_poison_vs_evented : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        %r = or i8 %x, 1
        ret i8 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        %c = call i32 @ext(i32 1)
        ret i8 0
      }
    ]) := by
  llvm_disprove []

/-- Witness with non-empty `module` AND pointer arg exercises `MemoryState.coverIds` path. -/
private def ptrMod : AST.TopLevel := [llvm|
  @g = constant i8 5, align 1
]

theorem pointer_argument_with_module : ¬ ([llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        %v = load i8, ptr @g, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove [.ptr 0 (.value (Pointer.null AST.DataLayout.default64LE 0))] (module := ptrMod)

set_option llvm_disprove.leaveGoals true in
/-- `llvm_disprove.leaveGoals` on a false `Avoids` leaf (`freeze i8 poison` can equal `0`) exercises `bv_decide` refutation. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-- Non-scalar (`<2 x i8>`) return on `Avoids` exercises `attemptAvoids` non-bv/float early exit. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define <2 x i8> @f() {
      entry:
        %x = freeze i8 poison
        ret <2 x i8> <i8 1, i8 2>
      }
    ] ⊒ [llvm-definition|
      define <2 x i8> @f() {
      entry:
        ret <2 x i8> <i8 1, i8 2>
      }
    ]) := by llvm_disprove []
  trivial

/-- Instruction before `alloca` exercises `RelocRule` `"unmoved"` (`choiceFreeUnmoved` / `stepUnmoved`). -/
theorem instruction_before_alloca : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %y = add i8 1, 2
        %a = alloca i8, align 1
        store i8 %y, ptr %a, align 1
        %v = load i8, ptr %a, align 1
        ret i8 %v
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by
  llvm_disprove []

/-- Dangling pointer witness (`allocId = 5 ≥ nextAllocId`) exercises `MemoryState.coverIds`. -/
theorem dangling_pointer_witness : ¬ ([llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        ret i8 1
      }
    ] ⊒ [llvm-definition|
      define i8 @f(ptr %p) {
      entry:
        ret i8 2
      }
    ]) := by
  llvm_disprove [.ptr 0 (.value { prov := .concrete 5, addrWidth := 64, addr := 16 })]

/-- Evented source vs silent `.ub` target exercises `buildRelocClosing` `cYw.isAppOf Config.ub` (`events = true`). -/
theorem evented_source_vs_silent_ub : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 1)
        ret i32 %r
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        %u = sdiv i32 1, 0
        ret i32 %u
      }
    ]) := by
  llvm_disprove []

/-- Source `.ub` vs target `.staticError` exercises `distinguishes` `| .ub _, _ => false`. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %v = load i8, ptr @missing_global, align 1
        ret i8 %v
      }
    ]) := by llvm_disprove []
  trivial

/-- Looping source vs `.ub` target exercises `runSourceDet`, `classifyRelocRun`, and `certifySourceByOracleRun` non-halted paths. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        br label %entry
      }
    ] ⊒⟨smallStepEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ]) := by llvm_disprove []
  trivial

/-- `alloca` + `freeze i8 poison` exercises `classifyRelocRun` unsupported-choice error. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %a = alloca i8, align 1
        %x = freeze i8 poison
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

set_option maxHeartbeats 0 in
/-- `nofpclass(1) half` with `fsub` NaN exercises `certifySourceByOracleRun` catch/rollback path. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define nofpclass(1) half @f(half %x) {
      entry:
        %a = fsub half 0.0, %x
        ret half %a
      }
    ] ⊒ [llvm-definition|
      define nofpclass(1) half @f(half %x) {
      entry:
        ret half poison
      }
    ]) := by llvm_disprove [.float .half (.value (IEEEFloat.ofNatBits 0x7E40))]
  trivial

/-- Evented target returning `<2 x i8>` vs `freeze poison` source exercises `attemptAvoids` evented non-scalar exit. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define <2 x i8> @f() {
      entry:
        %x = freeze i8 poison
        ret <2 x i8> <i8 1, i8 2>
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define <2 x i8> @f() {
      entry:
        %r = call i32 @ext(i32 1)
        ret <2 x i8> <i8 1, i8 2>
      }
    ]) := by llvm_disprove []
  trivial

/-- Target with volatile load (unquotable trace event) vs `freeze poison` source exercises `attemptAvoids` `quoteTrace?` none. -/
private def volMod : AST.TopLevel := [llvm|
  @vg = global i8 0, align 1
]

example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        %v = load volatile i8, ptr @vg, align 1
        ret i8 %v
      }
    ]) := by llvm_disprove [] (module := volMod)
  trivial

/-- Target with `undef` `i8` (>12 distinct oracle outcomes) vs `freeze` + `switch` exercises `cands.length ≥ 12` cap fast. -/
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
    ] ⊒[SemanticsConfig.withUndef] [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 undef
      }
    ]) := by llvm_disprove []
  trivial

/-- `freeze i8 poison` + `condBr` where branch 1 closes via `bv_omega` (`continue`) and branch 2 is false. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        %b = trunc i8 %x to i1
        br i1 %b, label %t, label %e
      t:
        %r = or i8 %x, 1
        ret i8 %r
      e:
        ret i8 %x
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ]) := by llvm_disprove []
  trivial

/-- `freeze i8 poison` where `x + x ≠ 1` is not closed by `llvm_simp` but IS closed by `bv_omega` (`runAvoidsRest` `if closed then continue`). -/
theorem freeze_poison_closed_by_bv_omega : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %x = freeze i8 poison
        %y = add i8 %x, %x
        ret i8 %y
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 1
      }
    ]) := by
  llvm_disprove []

/-- Source with `phi` referencing `undef` (making `phisChoiceFree = false`) + external call exercises `classifyRelocRun` event+choice error. -/
example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i32 @f() {
      entry:
        %r = call i32 @ext(i32 1)
        ret i32 %r
      dead:
        %p = phi i8 [undef, %entry]
        ret i32 0
      }
    ] ⊒⟨extEnv⟩ [llvm-definition|
      define i32 @f() {
      entry:
        ret i32 1
      }
    ]) := by llvm_disprove []
  trivial

/-- Source calling `@malloc` (takes address choice without oracle draw, not in `relocRules`) exercises `classifyRelocRun` unsupported-choice error. -/
private def mallocEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare ptr @malloc(i64)]]⟩ .alive2

example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %p = call ptr @malloc(i64 4)
        ret i8 1
      }
    ] ⊒⟨mallocEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 2
      }
    ]) := by llvm_disprove []
  trivial

/-- Source allocates, passes moved pointer to external call, then aborts; target calls with global (`tracePrefixNotRelocB = false` in `buildRelocClosing`). -/
private def extPtrEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @extp(ptr)]]⟩ .alive2

example : True := by
  fail_if_success
    have : ¬ ([llvm-definition|
      define i8 @f() {
      entry:
        %a = alloca i8, align 1
        call void @extp(ptr %a)
        %u = sdiv i8 1, 0
        ret i8 %u
      }
    ] ⊒⟨extPtrEnv⟩ [llvm-definition|
      define i8 @f() {
      entry:
        call void @extp(ptr @vg)
        ret i8 0
      }
    ]) := by llvm_disprove [] (module := volMod)
  trivial

/-! ### Direct internal helper tests for defensive / error paths in `Stepper.lean` -/

#guard nextInstrDesc (.ub "") == "stopped"

private def emptyBlocksDef : AST.Definition := {
  prototype := { name := .name "empty", «type» := .function (.ret (.int 8)) [] }
  args := []
  blocks := []
}

private def staticErrDef : AST.Definition := [llvm-definition|
  define i8 @f() {
  entry:
    %v = load i8, ptr @missing_global, align 1
    ret i8 %v
  }
]

open Lean Meta Elab Tactic in
example : True := by
  run_tac do
    -- 1. `kernelTheorem` rejects metavariables
    let m ← mkFreshExprMVar (some (mkConst ``True))
    try
      discard <| kernelTheorem (mkConst ``True) m
      throwError "expected kernelTheorem mvar error"
    catch _ => pure ()
    -- 2. `requireNotRefinedConfigs` rejects non-refutation goal (`True`)
    try
      discard <| requireNotRefinedConfigs
      throwError "expected requireNotRefinedConfigs error"
    catch _ => pure ()
    -- 3. `attemptAvoids` catch handler when goal is not `¬ Config.IsRefinedBy`
    let dfltOracle ← mkAppOptM ``Inhabited.default #[some (mkConst ``OracleState), none]
    let srcE := mkConst ``namedSrc
    let tgtE := mkConst ``namedTgt
    let errE := mkConst ``staticErrDef
    let nilArgs := mkApp (mkConst ``List.nil [0]) (mkConst ``RegisterValue)
    let okAv ← attemptAvoids {} {} srcE tgtE nilArgs false (some (default, dfltOracle))
    if okAv then throwError "expected attemptAvoids to fail on True"
    -- 4. `replaceTargetByExecution` `| _ =>` (non-halted target with explicit oracle)
    --    and `catch e` (goal `¬ Config.IsRefinedBy [] (.ub "") (.ub "")` fails kernel check)
    let ubCfg := mkApp (mkConst ``Semantics.Config.ub) (mkStrLit "")
    let nilIds := mkApp (mkConst ``List.nil [0]) (mkConst ``AllocId)
    let dummyGoalTy := mkNot (mkApp3 (mkConst ``Config.IsRefinedBy) nilIds ubCfg ubCfg)
    let g1 ← mkFreshExprMVar (some dummyGoalTy)
    let saved ← getGoals
    setGoals [g1.mvarId!]
    let rNonHalt ← replaceTargetByExecution {} {} srcE errE nilArgs (some (default, dfltOracle))
    unless rNonHalt matches .failed do throwError "expected .failed on staticError target"
    let rCatch ← replaceTargetByExecution {} {} srcE tgtE nilArgs (some (default, dfltOracle))
    unless rCatch matches .failed do throwError "expected .failed on mismatched goal"
    -- 5. `certifySourceByExecution` `catch e` (mismatched `cX` fails kernel check)
    let okSrc ← certifySourceByExecution {} {} srcE nilArgs
    if okSrc then throwError "expected certifySourceByExecution to fail on mismatched cX"
    -- 6. `certifySourceByRelocation` with `blocks = []` (`c0 = .staticError`, hits `_ => true` and `reloc-initial-objects`)
    let okRel ← certifySourceByRelocation {} {} (mkConst ``emptyBlocksDef) nilArgs
    if okRel then throwError "expected certifySourceByRelocation to fail on emptyBlocksDef"
    -- 7. `certifySourceByRelocation` with overlapping initial objects (`objsDisjB = false`)
    let o1 : MemoryObject := MemoryObject.mk 0 16 8 1 0 "g1" .alive .global false #[]
    let o2 : MemoryObject := MemoryObject.mk 1 16 8 1 0 "g2" .alive .global false #[]
    let badMem : MemoryState := { objects := AssocMap.mk [(0, o1), (1, o2)], nextAllocId := 2 }
    let okRel2 ← certifySourceByRelocation {} { mem := badMem } srcE nilArgs
    if okRel2 then throwError "expected certifySourceByRelocation to fail on overlapping objects"
    setGoals saved
  trivial

end LeanNanoLlvm.Tests.Tactic.DisproveStepper
