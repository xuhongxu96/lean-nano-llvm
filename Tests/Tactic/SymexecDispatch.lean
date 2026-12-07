import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.Refinement.Refutation.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Dispatch, Branch/Switch, Event, and `Avoids` Coverage

Directly unit-tests `solveEvalPhis` (`List.find?` fallback), `condBrValue?`, `switchValue?`,
`trySplitSwitch`, `stepByExec` (`"event-refined"`, `"avoid"`, `"avoid-event"`), `stepAvoids`,
and `stepLastResort` (volatile store events and `"right"` debug logging).
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecDispatch

open Lean Elab Tactic Meta
open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `solveEvalPhis` `List.find?` fallback (non-`rfl` symbolic `BlockId`) -/

example (dl : AST.DataLayout) (cfg : SemanticsConfig) (regs : AssocMap AST.Identifier RegisterValue)
    (mem : MemoryState) (b : AST.BlockId) :
    ∃ ups, ∀ res,
      EvalPhis dl cfg regs b mem
        [(.id (.name "x"), .phi (.int 8) {} [(.int 0, b)] [])]
        res ↔ res = .ok (ups, mem) := by
  apply Exists.intro
  run_tac solveEvalPhis 4

/-! ### `condBrValue?` on `poison` and concrete `1#1` -/

theorem branch_on_poison :
    [llvm-definition|
      define i8 @f() {
      entry:
        br i1 poison, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] := by
  llvm_intro
  run_tac do
    let r ← condBrValue? true
    unless r.isNone do throwError "expected none on condBr poison"
  llvm_symexec

theorem branch_on_true :
    [llvm-definition|
      define i8 @f() {
      entry:
        br i1 true, label %t, label %f
      t:
        ret i8 1
      f:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 1
      }
    ] := by
  llvm_intro
  run_tac do
    let r ← condBrValue? true
    unless r.isNone do throwError "expected none on concrete condBr true"
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-! ### `switchValue?` and `trySplitSwitch` edge cases -/

/-- `switchValue?` failing on `True` (logs under `LNL_SYMEXEC_LOG`). -/
example : True := by
  run_tac do
    let r ← switchValue? true
    unless r.isNone do throwError "expected none on True"
  trivial

/-- `switchValue?` on `poison` scrutinee. -/
theorem switch_on_poison :
    [llvm-definition|
      define i8 @f() {
      entry:
        switch i8 poison, label %dflt [ i8 0, label %c0 ]
      c0:
        ret i8 1
      dflt:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 0
      }
    ] := by
  llvm_intro
  run_tac do
    let r ← switchValue? true
    unless r.isNone do throwError "expected none on switch poison"
  llvm_symexec

/-- `switchValue?` on concrete `0#8` scrutinee. -/
theorem switch_on_constant :
    [llvm-definition|
      define i8 @f() {
      entry:
        switch i8 0, label %dflt [ i8 0, label %c0 ]
      c0:
        ret i8 1
      dflt:
        ret i8 2
      }
    ] ⊒ [llvm-definition|
      define i8 @f() {
      entry:
        ret i8 1
      }
    ] := by
  llvm_intro
  run_tac do
    let r ← switchValue? true
    unless r.isNone do throwError "expected none on concrete switch 0"
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `trySplitSwitch` on empty case list (`cases = []`). -/
theorem switch_without_cases :
    [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        switch i8 %x, label %dflt [ ]
      dflt:
        ret i8 1
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 1
      }
    ] := by
  llvm_intro
  cases arg0 using PoisonOr.casesOn'
  · llvm_symexec
  · run_tac do
      let ok ← trySplitSwitch (.term ``AST.Terminator.switch) .halted
      unless !ok do throwError "expected false on empty switch cases"
    llvm_symexec
    exact RegisterValue.IsRefinedBy.refl _

-- `trySplitSwitch` when `h_sw` already mentions the scrutinee (`already = true`).
set_option linter.unusedVariables false in
example (st : MachineState) (fn : AST.Definition) (b : BitVec 8) (h_sw : (0#8) ≠ b) :
    Config.IsRefinedBy []
      (.running { st with frames := [{
        defn := fn
        curBlock := .name "entry"
        remainingCode := []
        terminator := (.void 0,
          .switch (.int 8) (.identifier (.local_id (.name "x"))) (.name "dflt") [(0, .name "c0")])
        registers := AssocMap.empty.insert (.local_id (.name "x")) (.bv 8 (.value b))
      }] }) (.ub "") → True := by
  intro hSw
  run_tac do
    let g ← getMainGoal
    let swTy ← g.withContext do return (← getLCtx).findFromUserName? `hSw |>.get!.type
    let gSw ← g.withContext <| mkFreshExprMVar swTy
    setGoals [gSw.mvarId!]
    let ok ← trySplitSwitch (.term ``AST.Terminator.switch) .halted
    unless !ok do throwError "expected false when h_sw already exists"
    setGoals [g]
  trivial

example :
    ([llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        %y = add i8 %x, 1
        switch i8 %y, label %dflt [ i8 0, label %c0 ]
      c0:
        ret i8 1
      dflt:
        ret i8 1
      }
    ] ⊒ [llvm-definition|
      define i8 @f(i8 %x) {
      entry:
        ret i8 1
      }
    ]) → True := by
  intro hG
  run_tac do
    let g ← getMainGoal
    let ty ← g.withContext do return (← getLCtx).findFromUserName? `hG |>.get!.type
    let gSw ← g.withContext <| mkFreshExprMVar ty
    setGoals [gSw.mvarId!]
    evalTactic (← `(tactic| llvm_intro))
    evalTactic (← `(tactic| cases $(mkIdent `arg0):ident using PoisonOr.casesOn'))
    let gs ← getGoals
    setGoals [gs[1]!]
    evalTactic (← `(tactic| llvm_symexec))
    setGoals [g]
  trivial

/-- `switchValue?` on folded `def` config (`term = none`), symbolic width `w`, and symbolic `cases`. -/
private def foldedSwitchCfg (st : MachineState) (fn : AST.Definition) (b : BitVec 8) :
    Semantics.Config :=
  .running { st with frames := [{
    defn := fn
    curBlock := .name "entry"
    remainingCode := []
    terminator := (.void 0,
      .switch (.int 8) (.identifier (.local_id (.name "x"))) (.name "dflt") [(0, .name "c0")])
    registers := AssocMap.empty.insert (.local_id (.name "x")) (.bv 8 (.value b))
  }] }

set_option linter.unusedVariables false in
example (st : MachineState) (fn : AST.Definition) (b : BitVec 8)
    (w : Nat) (bw : BitVec w) (cs : List (Int × AST.BlockId)) :
    Config.IsRefinedBy [] (foldedSwitchCfg st fn b) (.ub "") ∧
    Config.IsRefinedBy []
      (.running { st with frames := [{
        defn := fn
        curBlock := .name "entry"
        remainingCode := []
        terminator := (.void 0,
          .switch (.int w) (.identifier (.local_id (.name "x"))) (.name "dflt") [])
        registers := AssocMap.empty.insert (.local_id (.name "x")) (.bv w (.value bw))
      }] }) (.ub "") ∧
    Config.IsRefinedBy []
      (.running { st with frames := [{
        defn := fn
        curBlock := .name "entry"
        remainingCode := []
        terminator := (.void 0,
          .switch (.int 8) (.identifier (.local_id (.name "x"))) (.name "dflt") cs)
        registers := AssocMap.empty.insert (.local_id (.name "x")) (.bv 8 (.value b))
      }] }) (.ub "") → True := by
  intro hAll
  run_tac do
    let g ← getMainGoal
    let hTy ← g.withContext do return (← getLCtx).findFromUserName? `hAll |>.get!.type
    let pFold := hTy.getArg! 0
    let rest1 := hTy.getArg! 1
    let pW := rest1.getArg! 0
    let pCs := rest1.getArg! 1
    -- 1. Folded `def` config: `Step.switch_val_det` unfolds it, `c.find? switch` returns `none`
    let gFold ← g.withContext <| mkFreshExprMVar pFold
    setGoals [gFold.mvarId!]
    let rFold ← switchValue? true
    unless rFold.isNone do throwError "expected none on folded switch config"
    -- 2. Symbolic width `w : Nat`: `wE.rawNatLit? = none`
    let gW ← g.withContext <| mkFreshExprMVar pW
    setGoals [gW.mvarId!]
    let rW ← switchValue? true
    unless rW.isNone do throwError "expected none on symbolic width switch"
    -- 3. Symbolic `cases`: `evalExpr` throws
    let gCs ← g.withContext <| mkFreshExprMVar pCs
    setGoals [gCs.mvarId!]
    let rCs ← switchValue? true
    unless rCs.isNone do throwError "expected none on symbolic switch cases"
    setGoals [g]
  trivial

-- `trySplitSwitch` on a `let`-bound fvar scrutinee (hits `subst` catch).
set_option linter.unusedVariables false in
example (st : MachineState) (fn : AST.Definition) (x : BitVec 8) :
    let b : BitVec 8 := x + 1#8
    Config.IsRefinedBy []
      (.running { st with frames := [{
        defn := fn
        curBlock := .name "entry"
        remainingCode := []
        terminator := (.void 0,
          .switch (.int 8) (.identifier (.local_id (.name "x"))) (.name "dflt") [(0, .name "c0")])
        registers := AssocMap.empty.insert (.local_id (.name "x")) (.bv 8 (.value b))
      }] }) (.ub "") → True := by
  intro b hSw
  run_tac do
    let g ← getMainGoal
    let swTy ← g.withContext do return (← getLCtx).findFromUserName? `hSw |>.get!.type
    let gSw ← g.withContext <| mkFreshExprMVar swTy
    setGoals [gSw.mvarId!]
    let ok ← trySplitSwitch (.term ``AST.Terminator.switch) .halted
    unless ok do throwError "expected trySplitSwitch to succeed on let-bound scrutinee"
    setGoals [g]
  trivial

/-! ### `stepByExec "event-refined"` (success & non-refined failure) and `stepLastResort` volatile store + `"right"` -/

/-- External call passing `poison` (from `arg0`) on source and `freeze`d value on target exercises
    `stepByExec "event-refined"` via `stepLastResort` both-calls path. -/
theorem call_poison_vs_frozen_argument :
    [llvm-definition|
      define void @f(i8 %x) {
      entry:
        call void @ext(i8 %x)
        ret void
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i8)]]⟩ .alive2⟩
    [llvm-definition|
      define void @f(i8 %x) {
      entry:
        %y = freeze i8 %x
        call void @ext(i8 %y)
        ret void
      }
    ] := by
  llvm_intro
  llvm_norm_env
  cases arg0 using PoisonOr.casesOn'
  · llvm_symexec
  · llvm_symexec
    exact RegisterValue.IsRefinedBy.refl _

/-- External call passing `0` vs `1` exercises `stepByExec "event-refined"` failure ("events are not refined"). -/
example :
    ([llvm-definition|
      define void @f() {
      entry:
        call void @ext(i8 0)
        ret void
      }
    ] ⊒⟨RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i8)]]⟩ .alive2⟩
    [llvm-definition|
      define void @f() {
      entry:
        call void @ext(i8 1)
        ret void
      }
    ]) → True := by
  intro hBad
  run_tac do
    let g ← getMainGoal
    let ty ← g.withContext do return (← getLCtx).findFromUserName? `hBad |>.get!.type
    let gBad ← g.withContext <| mkFreshExprMVar ty
    setGoals [gBad.mvarId!]
    evalTactic (← `(tactic| llvm_intro))
    let ok ← stepByExec "event-refined"
    unless !ok do throwError "expected event-refined to fail on 0 vs 1"
    setGoals [g]
  trivial

/-- Volatile `store` with equal values (`42` vs `42`) exercises `stepLastResort` non-call `"event"`. -/
example :
    let d := [llvm-definition|
      define void @f() {
      entry:
        %p = alloca i8, align 1
        store volatile i8 42, ptr %p, align 1
        ret void
      }
    ]
    let c := (execStep default (initCallConfig .alive2 .default64LE {} ∅ ∅ d [])).2.1
    Config.WellFormed c → Config.IsRefinedBy [] c c := by
  intro d c hwfMem
  dsimp only [c, d, initCallConfig] at hwfMem ⊢
  run_tac do
    let ok ← stepLastResort (.instr ``AST.Instruction.store) (.instr ``AST.Instruction.store)
    unless ok do throwError "expected stepLastResort to match volatile store events"
  llvm_symexec
  exact RegisterValue.IsRefinedBy.refl _

/-- `stepLastResort` `"right"` succeeding under `debug_env` (hits `lastResort: right ok`). -/
example :
    let dY := [llvm-definition|
      define void @f() {
      entry:
        %p = alloca i8, align 1
        store i8 0, ptr %p, align 1
        ret void
      }
    ]
    let cY := (execStep default (initCallConfig .alive2 .default64LE {} ∅ ∅ dY [])).2.1
    Config.IsRefinedBy [] (.halted .void {}) cY → True := by
  intro dY cY hG
  dsimp only [cY, dY, initCallConfig] at hG
  run_tac do
    let g ← getMainGoal
    let ty ← g.withContext do return (← getLCtx).findFromUserName? `hG |>.get!.type
    let gR ← g.withContext <| mkFreshExprMVar ty
    setGoals [gR.mvarId!]
    let ok ← stepLastResort .halted (.instr ``AST.Instruction.store)
    unless ok do throwError "expected stepLastResort right to step store"
    setGoals [g]
  trivial

/-! ### `stepAvoids` and `stepByExec "avoid"` / `"avoid-event"` -/

example (ev : TraceEvent) :
    let env := RefinementEnv.ofTopLevel ⟨[.declaration [llvm-declaration| declare void @ext(i8)]]⟩ .alive2
    let d := [llvm-definition|
      define i8 @f() {
      entry:
        %p = alloca i8, align 1
        store i8 0, ptr %p, align 1
        call void @ext(i8 0)
        ret i8 0
      }
    ]
    let c := (execStep default (initCallConfig env.cfg env.dl {} env.fns env.decls d [])).2.1
    Config.Avoids [] c (.terminates [ev] (.bv 8 (.value 1#8)) {}) → True := by
  intro env d c hAv
  dsimp only [c, d, env, RefinementEnv.ofTopLevel, initCallConfig] at hAv
  run_tac do
    let g ← getMainGoal
    let avTy ← g.withContext do return (← getLCtx).findFromUserName? `hAv |>.get!.type
    let gAv ← g.withContext <| mkFreshExprMVar avTy
    setGoals [gAv.mvarId!]
    -- 1. `avoid-event` on non-emitting `store` (hits "the source emits no event")
    let okNoEv ← stepByExec "avoid-event"
    unless !okNoEv do throwError "expected avoid-event to fail on non-volatile store"
    -- 2. `stepAvoids` on `store` (hits `stepByExec "avoid"`)
    let okAv ← stepAvoids (.instr ``AST.Instruction.store)
    unless okAv do throwError "expected stepAvoids to step store via avoid"
    -- 3. `stepAvoids` on `call void @ext(i8 0)` (hits `stepByExec "avoid-event"` + `h_ev_match`)
    let okCall ← stepAvoids (.instr ``AST.Instruction.call)
    unless okCall do throwError "expected stepAvoids to step call via avoid-event"
    -- 4. `stepAvoids` on `.term` (hits `| .term _ => true` in `stepAvoids`)
    let okTerm ← stepAvoids (.term ``AST.Terminator.ret)
    unless okTerm do throwError "expected stepAvoids to step ret"
    setGoals [g]
  trivial

/-- `stepAvoids` falling through to `trySplitOnePoisonOr` and `trySplitOneBoolBv`. -/
example (p : PoisonOr (BitVec 8)) : True := by
  run_tac do
    let ok ← stepAvoids (.instr ``AST.Instruction.alloca)
    unless ok do throwError "expected stepAvoids to split PoisonOr"
  all_goals trivial

example (b : BitVec 1) : (if b == 1#1 then (1 : Nat) else 1) = 1 := by
  run_tac do
    let ok ← stepAvoids (.instr ``AST.Instruction.alloca)
    unless ok do throwError "expected stepAvoids to split BitVec 1"

example : Config.IsRefinedBy [] (.halted .void {}) (.halted .void {}) := by
  run_tac do
    let ok1 ← stepByExec "event"
    let ok2 ← stepByExec "event-refined"
    unless !ok1 && !ok2 do throwError "expected event and event-refined to fail on halted configs"
  exact Config.IsRefinedBy.refl _ _

example : True := by
  run_tac do
    let ok ← stepAvoids (.term ``AST.Terminator.ret)
    unless !ok do throwError "expected false on True goal"
  trivial

end LeanNanoLlvm.Tests.Tactic.SymexecDispatch
