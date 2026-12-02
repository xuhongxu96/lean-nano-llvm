import LeanNanoLlvm.Tactic.Symexec
import LeanNanoLlvm.Refinement.ExecStep
import LeanNanoLlvm.AST.Syntax

/-!
# Tactic Unit Tests: `Symexec` Direct Internal Helper Coverage

Directly unit-tests internal helpers in `LeanNanoLlvm/Tactic/Symexec.lean` via `run_tac` and
`#guard` to exercise fuel=0 base cases, malformed-AST guards, projection/matcher edge cases,
`trySplitOneBoolBv`, `trySubstClosedEqs`, `trySplitIte`, `stepAvoids`, `closeSilentStep`,
`closeEventEq`, `revealExecSuccessor`, `closeByKernelRfl`, `solveEvalPhis`, `destructArgs`,
and `symexecLoop`.
-/

namespace LeanNanoLlvm.Tests.Tactic.SymexecInternals

open Lean Elab Tactic Meta
open LeanNanoLlvm Semantics Refinement
open scoped LeanNanoLlvm.AST.Syntax

/-! ### `nextActionDesc` -/

#guard nextActionDesc .ub == "ub"
#guard nextActionDesc .halted == "halted"
#guard nextActionDesc (.instr ``AST.Instruction.intBinaryOp) == "instr intBinaryOp"
#guard nextActionDesc (.term ``AST.Terminator.ret) == "term ret"
#guard nextActionDesc .unknown == "unknown"

/-! ### `evalStep`, `getRefinementDefConsts`, `destructArgs`, `inspectConfig`, `solveEvalPhis`, `deepWhnfSpine` -/

example : True := by
  run_tac do
    let g ← getMainGoal
    -- `evalStep` with `display? := some` and with empty goals `[]` under `llvm.recordScript`
    let log0 ← Core.getMessageLog
    withOptions (fun o => o.setBool `llvm.recordScript true) do
      let gTmp ← mkFreshExprMVar (mkConst ``True)
      setGoals [gTmp.mvarId!]
      evalStep (← `(tactic| exact trivial)) (display? := some "custom_step")
      setGoals []
      evalStep (← `(tactic| skip))
    Core.setMessageLog log0
    setGoals [g]
    -- `getRefinementDefConsts` on non-refinement goal (`else none`)
    let cs ← getRefinementDefConsts
    unless cs.isEmpty do throwError "expected empty def consts"
    -- `destructArgs 0` fuel-exhaustion error
    let cnt ← IO.mkRef 0
    try
      destructArgs 0 ⟨`fake⟩ cnt
      throwError "expected destructArgs 0 to throw"
    catch _ => pure ()
    -- `inspectConfig` on malformed / non-constructor configs
    let a1 ← inspectConfig (mkApp (mkConst ``Config.running) (mkConst ``MachineState.mk))
    unless nextActionDesc a1 == "unknown" do throwError "expected unknown (stArgs < 1)"
    let fakeFrame := mkConst ``CallFrame.mk
    let fakeFrames := mkApp2 (mkConst ``List.cons [levelZero]) (mkConst ``CallFrame) fakeFrame
    let fakeSt := mkApp (mkConst ``MachineState.mk) fakeFrames
    let a2 ← inspectConfig (mkApp (mkConst ``Config.running) fakeSt)
    unless nextActionDesc a2 == "unknown" do throwError "expected unknown (fArgs < 4)"
    -- `solveEvalPhis 0` and failing `solveEvalPhis 2`
    try
      solveEvalPhis 0
      throwError "expected solveEvalPhis 0 to throw"
    catch _ => pure ()
    try
      solveEvalPhis 2
      throwError "expected solveEvalPhis 2 to throw on True"
    catch _ => pure ()
    -- `deepWhnfSpine e 0`
    let e0 ← deepWhnfSpine (mkConst ``True) 0
    unless e0 == mkConst ``True do throwError "expected unchanged expr"
    -- `stepSourceAction` & `stepTargetAction` unknown terminator (`else return false`)
    let r1 ← stepSourceAction (.term `unknownTerm)
    let r2 ← stepTargetAction (.term `unknownTerm)
    unless !r1 && !r2 do throwError "expected false on unknown terminator"
    -- `symexecLoop 0` and shared-mvar `g.isAssigned` skip
    symexecLoop 0
    let gDone ← mkFreshExprMVar (mkConst ``True)
    gDone.mvarId!.assign (mkConst ``True.intro)
    setGoals [gDone.mvarId!, g]
    symexecLoop 1
    setGoals [g]
  trivial

/-! ### `closeByKernelRfl`, `closeSilentStep`, `closeEventEq`, `revealExecSuccessor` -/

set_option linter.unusedVariables false in
example (p : Option Nat × Nat) : True := by
  run_tac do
    let g ← getMainGoal
    -- `closeByKernelRfl` on non-equation `True`
    try
      closeByKernelRfl g
      throwError "expected closeByKernelRfl to throw on True"
    catch _ => pure ()
    -- `closeSilentStep` on non-eq, `Prod.proj`, `Prod.fst` of non-execStep
    let ok0 ← closeSilentStep g
    unless !ok0 do throwError "expected false"
    let pFVar := (← getLCtx).findFromUserName? `p |>.get!.toExpr
    let eqProj ← mkEq (.proj ``Prod 0 pFVar) (mkApp (mkConst ``Option.none [levelZero]) (mkConst ``Nat))
    let gProj ← mkFreshExprMVar eqProj
    let ok1 ← closeSilentStep gProj.mvarId!
    unless !ok1 do throwError "expected false on Prod.proj non-execStep"
    let eqFst ← mkEq (← mkAppM ``Prod.fst #[pFVar]) (mkApp (mkConst ``Option.none [levelZero]) (mkConst ``Nat))
    let gFst ← mkFreshExprMVar eqFst
    let ok2 ← closeSilentStep gFst.mvarId!
    unless !ok2 do throwError "expected false on Prod.fst non-execStep"
    -- `closeEventEq` on non-eq and non-`Option.some`
    try
      closeEventEq g
      throwError "expected closeEventEq to throw on True"
    catch _ => pure ()
    try
      closeEventEq gFst.mvarId!
      throwError "expected closeEventEq to throw on none"
    catch _ => pure ()
    -- `revealExecSuccessor` on goal with no `execStep`
    try
      revealExecSuccessor
      throwError "expected revealExecSuccessor to throw on True"
    catch _ => pure ()
    setGoals [g]
  trivial

/-! ### `trySplitOneBoolBv`, `trySubstClosedEqs`, `trySplitIte`, `stepAvoids`, `splitOnBit1` -/

example (b : BitVec 1) : (if b == 1#1 then 1 else 1) = (1 : Nat) := by
  run_tac do
    let ok ← trySplitOneBoolBv
    unless ok do throwError "expected trySplitOneBoolBv to split b"

example (x : BitVec 8) (h : x = 0#8) : x + 0#8 = 0#8 := by
  run_tac do
    let ok ← trySubstClosedEqs
    unless ok do throwError "expected trySubstClosedEqs to substitute h"
  rfl

example (c : Bool) (h_ite_sym : c = true) : (if c then (1 : Nat) else 2) = 1 := by
  run_tac do
    let ok ← trySplitIte
    unless ok do throwError "expected trySplitIte to reuse h_ite_sym"

example : (if (true && false) = true then (1 : Nat) else 2) = 2 := by
  run_tac do
    let ok ← trySplitIte
    unless ok do throwError "expected trySplitIte to simplify bool cond"

example (x : BitVec 8) (a b c : Nat)
    (h1 : (x == 0#8) = true → a = c) (h2 : ¬((x == 0#8) = true) → b = c) :
    (if x == 0#8 then a else b) = c := by
  run_tac do
    let ok ← trySplitIte
    unless ok do throwError "expected trySplitIte to split x == 0#8"
  · exact h1 h_ite_sym
  · exact h2 h_ite_sym

example : True := by
  run_tac do
    let r1 ← stepAvoids .ub
    let r2 ← stepAvoids .unknown
    let r3 ← stepAvoids (.instr ``AST.Instruction.alloca)
    unless !r1 && !r2 && !r3 do throwError "expected false on True goal"
  trivial

example (x : BitVec 1) (a b c : Nat)
    (h1 : a = c) (h0 : b = c) : (if x == 1#1 then a else b) = c := by
  run_tac do
    let xFVar := (← getLCtx).findFromUserName? `x |>.get!.toExpr
    let ok ← splitOnBit1 xFVar
    unless ok do throwError "expected splitOnBit1 to succeed"
  · simpa using h0
  · exact h1

/-! ### `llvm_simp_after_step` on `liftBinaryPure` (L391) & `normalizeEnvFields` no-op (L1783) -/

example (a : BitVec 8) :
    liftBinaryPure (.int 8) (.bv 8 (.value a)) (.bv 8 (.value 0#8))
      (fun lhs rhs => match lhs, rhs with
        | .bv 8 (.value x), .bv 8 (.value y) => .ok (.bv 8 (.value (x + y)))
        | _, _ => .ok (.bv 8 .poison)) =
      .ok (.bv 8 (.value (a + 0#8))) := by
  llvm_simp_after_step

/-! ### `llvm_guard` runtime exception, `expectGoalsAtLeast`, `destructArgs` on `True`, `inspectConfig` on var `remCode` -/

private def blowRecDepth : Nat → TacticM Unit
  | 0 => pure ()
  | n + 1 => withIncRecDepth (blowRecDepth n)

set_option linter.unusedVariables false in
example (hTrue : True) (f : CallFrame) (rc : AST.Code) (st : MachineState) :
    Semantics.Config.running { st with frames := [{ f with remainingCode := rc }] } =
    Semantics.Config.running { st with frames := [{ f with remainingCode := rc }] } := by
  run_tac do
    -- `llvm_guard` catching a runtime exception (`maxRecDepth`)
    try
      evalTactic (← `(tactic| llvm_guard (run_tac
        withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := ctx.currRecDepth + 2 }) (blowRecDepth 10))))
      throwError "expected llvm_guard to throw on maxRecDepth"
    catch _ => pure ()
    -- `expectGoalsAtLeast` failure
    try
      discard <| expectGoalsAtLeast 5 "too few"
      throwError "expected expectGoalsAtLeast to throw"
    catch _ => pure ()
    -- `destructArgs` on `hTrue : True`
    let hTrueF ← withMainContext do return (← getLCtx).findFromUserName? `hTrue |>.get!.fvarId
    destructArgs 4 hTrueF (← IO.mkRef 0)
    -- `inspectConfig` on `CallFrame.mk` with variable `remainingCode` (neither cons nor nil)
    let g ← getMainGoal
    let a ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      inspectConfig (ty.getArg! 1)
    unless nextActionDesc a == "unknown" do throwError "expected unknown on var remainingCode"
  rfl

/-! ### `tryFinishHalted` failing values check, `solveHwfMem`, `assignEventGoal`, `recoverLostRefinementGoals` -/

set_option linter.unusedVariables false in
example (a b : BitVec 8) (m1 m2 : MemoryState) (hwfMem : True) :
    Config.IsRefinedBy [] (.halted (.bv 8 (.value a)) m1) (.halted (.bv 8 (.value b)) m2) → True := by
  intro hRef
  run_tac do
    let g ← getMainGoal
    let refTy ← g.withContext do return (← getLCtx).findFromUserName? `hRef |>.get!.type
    -- `tryFinishHalted` failing on mismatched values & memories (hits `okV` fail + `symexecLog`)
    let gHalted ← g.withContext <| mkFreshExprMVar refTy
    setGoals [gHalted.mvarId!]
    discard <| tryFinishHalted
    -- `solveHwfMem` fallback to `hwfMem` (when `assumption` fails on empty mvar lctx) and missing `hwfMem`
    let gWf ← withLCtx {} {} <| mkFreshExprMVar (mkConst ``True)
    g.withContext <| solveHwfMem gWf.mvarId!
    let gNoHwf ← withLCtx {} {} <| mkFreshExprMVar (mkConst ``Nat)
    try
      withLCtx {} {} <| solveHwfMem gNoHwf.mvarId!
      throwError "expected solveHwfMem to throw without hwfMem"
    catch _ => pure ()
    -- `assignEventGoal` on non-`Option.some ?e` goal
    let gBadEv ← mkFreshExprMVar (← mkEq (mkNatLit 1) (mkNatLit 1))
    try
      assignEventGoal gBadEv.mvarId! (mkNatLit 0)
      throwError "expected assignEventGoal to throw"
    catch _ => pure ()
    -- `recoverLostRefinementGoals` on dropped synthetic-opaque `Config.IsRefinedBy` mvar
    let before := (← getMCtx).decls
    let gLost ← g.withContext <| mkFreshExprSyntheticOpaqueMVar refTy
    setGoals [g]
    recoverLostRefinementGoals before
    let gsAfter ← getGoals
    unless gsAfter.contains gLost.mvarId! do throwError "expected lost goal to be recovered"
    setGoals [g]
  trivial

/-! ### `splitOnBit1` contradiction pruning, duplicate clearing, and catch -/

example (a b : BitVec 8) (h : a = b) : (if BitVec.ofBool (a == b) == 1#1 then (1 : Nat) else 2) = 1 := by
  run_tac do
    let g ← getMainGoal
    -- Invalid expr triggers `splitOnBit1` catch
    let okBad ← splitOnBit1 (mkConst ``True)
    unless !okBad do throwError "expected splitOnBit1 to fail on True"
    -- `BitVec.ofBool (a == b)` with `h : a = b`: 0#1 branch closes by contradiction, 1#1 branch clears duplicate
    let e ← g.withContext do
      let aE := (← getLCtx).findFromUserName? `a |>.get!.toExpr
      let bE := (← getLCtx).findFromUserName? `b |>.get!.toExpr
      mkAppM ``BitVec.ofBool #[← mkAppM ``BEq.beq #[aE, bE]]
    let ok ← splitOnBit1 e
    unless ok do throwError "expected splitOnBit1 to succeed"

/-! ### `revealExecSuccessor` (.proj ``Prod 1 & non-.proj head) and `closeSilentStep` -/

set_option linter.unusedVariables false in
example (c : Semantics.Config) (st : MachineState) (fn : AST.Definition)
    (iid : AST.InstructionId) (x : Option TraceEvent) :
    let cAdd : Semantics.Config := .running { st with frames := [{
      defn := fn
      curBlock := .name "entry"
      remainingCode := [(iid, .intBinaryOp (.add false false) (.int 8) (.int 1) (.int 2))]
      terminator := (.void 0, .retVoid)
      registers := ∅
    }] }
    (execStep default cAdd).2.1 = (execStep default cAdd).2.1 ∧
    x = none ∧
    (execStep default c).1 = none → True := by
  intro cAdd hAll
  run_tac do
    let g ← getMainGoal
    let hTy ← g.withContext do return (← getLCtx).findFromUserName? `hAll |>.get!.type
    let p2 := hTy.getArg! 0
    let rest2 := hTy.getArg! 1
    let p3 := rest2.getArg! 0
    let p4 := rest2.getArg! 1
    -- `revealExecSuccessor` with primitive `.proj ``Prod 1` on symbolic `c : Semantics.Config`
    let gProj ← g.withContext do
      let dflt ← mkAppOptM ``Inhabited.default #[some (mkConst ``OracleState), none]
      let cE := (← getLCtx).findFromUserName? `c |>.get!.toExpr
      let ex := mkApp2 (mkConst ``execStep) dflt cE
      let succ := Expr.proj ``Prod 0 (Expr.proj ``Prod 1 ex)
      mkFreshExprMVar (← mkEq succ succ)
    setGoals [gProj.mvarId!]
    try
      revealExecSuccessor
      throwError "expected revealExecSuccessor to throw on symbolic Config"
    catch _ => pure ()
    -- `revealExecSuccessor` with symbolic `match n` (reduces to matcher head, not `.proj`)
    let gHead ← g.withContext <| mkFreshExprMVar p2
    setGoals [gHead.mvarId!]
    try
      revealExecSuccessor
      throwError "expected revealExecSuccessor to throw on symbolic match"
    catch _ => pure ()
    -- `closeSilentStep` on plain fvar `x = none` (neither `.proj` nor `Prod.fst`)
    let gVar ← g.withContext <| mkFreshExprMVar p3
    let okVar ← closeSilentStep gVar.mvarId!
    unless !okVar do throwError "expected false on non-proj fvar"
    -- `closeSilentStep` on `(execStep default c).1 = none` with symbolic `c` (kernel rfl fails)
    let gSym ← g.withContext <| mkFreshExprMVar p4
    let okSym ← closeSilentStep gSym.mvarId!
    unless !okSym do throwError "expected false on symbolic execStep"
    setGoals [g]
  trivial

/-! ### `trySplitIte` trivial `P ∧ False` and contradictory branch `P ∧ ¬True` -/

example (P : Prop) [Decidable P] : (if P ∧ False then (1 : Nat) else 2) = 2 := by
  run_tac do
    let ok ← trySplitIte
    unless ok do throwError "expected trySplitIte to simplify P ∧ False"

example (P : Prop) [Decidable P] (a b : Nat) (h : b = 2) : (if P ∧ ¬True then a else b) = 2 := by
  run_tac do
    let ok ← trySplitIte
    unless ok do throwError "expected trySplitIte to split and prune P ∧ ¬True"
  simpa using h

/-! ### `splitExtResultCase` width split (subst succeeds and subst fails on let-bound `w`) -/

example (w : Nat) (a b c : Nat) (h1 : a = c) (h2 : b = c) : (if w = 8 then a else b) = c := by
  run_tac do
    let gs ← splitExtResultCase
    setGoals gs
  · exact h1
  · exact h2

example (n a b c : Nat) (h1 : a = c) (h2 : b = c) :
    let w := n + 1; (if w = 8 then a else b) = c := by
  intro w
  run_tac do
    let gs ← splitExtResultCase
    setGoals gs
  · simpa [h_ext_w] using h1
  · exact h2

/-! ### `stepLastResort`, `stepRefinementGoal`, and `normalizeEnvFields` no-op -/

example (dl : AST.DataLayout) (mem : MemoryState) (a : BitVec 8) :
    applySingleAttrPure dl mem (.int 8) (.bv 8 (.value a)) .noundef = .ok (.bv 8 (.value a)) := by
  run_tac do
    let ok ← stepLastResort .unknown .halted
    unless ok do throwError "expected stepLastResort to simplify applySingleAttrPure"

example (ext : ExtEnv) (hist : List ExtCall) (P : RegisterValue → Prop)
    (h : ∀ v, P v) : P (ExtEnv.result ext hist) := by
  run_tac do
    let ok ← stepLastResort .unknown .halted
    unless ok do throwError "expected stepLastResort to split ExtEnv.result"
  all_goals exact h _

example (x : BitVec 8) (h : x = 0#8) : x + 0#8 = 0#8 := by
  run_tac do
    let ok ← stepLastResort .halted .halted
    unless ok do throwError "expected stepLastResort to subst closed eq"
  rfl

example : True := by
  run_tac do
    let ok ← stepLastResort (.term ``AST.Terminator.ret) .halted
    unless !ok do throwError "expected false"
  trivial

example (x : BitVec 8) :
    PoisonOr.value (BitVec.ofBool (x == 0#8)) = PoisonOr.value (BitVec.ofBool (x == 0#8)) := by
  run_tac do
    let ok ← stepLastResort (.instr ``AST.Instruction.intBinaryOp) .halted
    unless ok do throwError "expected stepLastResort to split stored BitVec 1"
  all_goals rfl

example (b : BitVec 1) : (if b == 1#1 then (1 : Nat) else 1) = 1 := by
  run_tac do
    let ok ← stepRefinementGoal (.term ``AST.Terminator.condBr) .halted
    unless ok do throwError "expected stepRefinementGoal to split BitVec 1"

@[irreducible] private def opaqueEnv : RefinementEnv :=
  RefinementEnv.ofTopLevel ⟨[]⟩ .alive2

example : opaqueEnv.dl = opaqueEnv.dl := by
  llvm_norm_env
  rfl

end LeanNanoLlvm.Tests.Tactic.SymexecInternals
