import LeanNanoLlvm.Tactic.Symexec.Exec

/-! # Symbolic Execution Loop: `Avoids`, External Results, and `llvm_symexec` -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

section Tactics

open Lean Meta Elab Tactic

/-- The `Avoids` side (`LeanNanoLlvm.Refinement.Disprove.Avoids`, named here without importing it). -/
private def avoidsSide : ForallSide :=
  { detStep := `LeanNanoLlvm.Refinement.Config.Avoids.of_det_step
    freezePoison := `LeanNanoLlvm.Refinement.Config.Avoids.of_freeze_poison }

/-- One step on a refutation goal `Config.Avoids ids c trY vY memY`: step `c` for every successor
(its universally quantified choices become variables), split on a symbolic branch or poison, or,
at a halted `c`, leave the statement that its value does not match (bit vectors in the choice
variables). -/
def stepAvoids (act : NextAction) : TacticM Bool := do
  match act with
  | .halted =>
    tryStep do
      let ofHaltedAborts := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_halted_aborts
      let ofHalted := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_halted
      let nrb := mkIdent `LeanNanoLlvm.Refinement.notRefinesB_bv_value
      let nrbp := mkIdent `LeanNanoLlvm.Refinement.notRefinesB_bv_value_poison
      evalStep (← `(tactic| first | exact $ofHaltedAborts:ident | apply $ofHalted:ident))
      discard <| tryStep (evalStep (← `(tactic| simp only [$nrb:ident, $nrbp:ident, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq])))
  | .ub => return false
  | .unknown => revealConfigArg 1
  | _ =>
    if ← stepTargetAction act avoidsSide then return true
    if ← tryStepFreezePoison .halted act avoidsSide then return true
    if ← trySplitBranchValue .halted act avoidsSide then return true
    if ← stepByExec "avoid" then return true
    if ← stepByExec "avoid-event" then return true
    if ← trySplitOnePoisonOr then return true
    if ← trySplitOneBoolBv then return true
    trySplitIte

/-- A stuck step that depends on a symbolic `i1` value already computed (e.g. `llvm.assume` of a
comparison): split on the first such value stored in the goal, `.bv 1 (.value b)` with `b`
mentioning variables, so the step can evaluate in each case. -/
def trySplitStoredBit1 : TacticM Bool := do
  if (← IO.getEnv "LNL_SYMEXEC_NO_BIT1").isSome then return false
  let tgt ← instantiateMVars (← getMainTarget)
  let isBit1Val (x : Expr) : Bool :=
    x.isAppOfArity ``PoisonOr.value 2 && (x.getArg! 0).isAppOfArity ``BitVec 1 &&
      ((x.getArg! 0).getArg! 0) == mkNatLit 1 && (x.getArg! 1).hasFVar &&
      !(x.getArg! 1).isFVar && !(x.getArg! 1).hasMVar
  let some v := tgt.find? isBit1Val | return false
  splitOnBit1 (v.getArg! 1)

/-- One case of a generalized external result (`trySplitExtResult`): evaluate its type check
(splitting on its width, substituted when equal), then its attribute checks. -/
def splitExtResultCase : TacticM (List MVarId) := do
  -- its type check: a value of another form is replaced (by zero); one of this form
  -- whose width (or length) is another, too: split on the width and substitute it
  discard <| tryStep (evalStep (← `(tactic| simp only [RegisterValue.matchesType, beq_iff_eq, withSiteAttrs,
    Bool.false_eq_true, ↓reduceIte])))
  let cond? ← withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let isW (x : Expr) : Bool := x.isAppOfArity ``ite 5 && (x.getArg! 1).isAppOfArity ``Eq 3 &&
      (((x.getArg! 1).getArg! 1).isFVar || ((x.getArg! 1).getArg! 2).isFVar)
    return (tgt.find? isW).map (·.getArg! 1)
  if let some c := cond? then
    let nm := (← getMainDecl).lctx.getUnusedName `h_ext_w
    let hn := mkIdent nm
    let (bcPos, bcNeg) ← (← getMainGoal).byCases c nm
    let mut gs' : List MVarId := []
    -- equal: substitute the width
    let gPos ← try pure (← Lean.Meta.subst bcPos.mvarId bcPos.fvarId)
      catch _ => pure bcPos.mvarId
    setGoals [gPos]
    discard <| tryStep (evalStep (← `(tactic| simp only [↓reduceIte])))
    gs' := gs' ++ (← getGoals)
    setGoals [bcNeg.mvarId]
    discard <| tryStep (evalStep (← `(tactic| simp only [$hn:ident, ↓reduceIte, not_false_eq_true])))
    gs' := gs' ++ (← getGoals)
    setGoals gs'
  let mut gs'' : List MVarId := []
  for g in ← getGoals do
    setGoals [g]
    discard <| tryStep (evalStep (← `(tactic| simp only [RegisterValue.nullOf, List.replicate])))
    simpValueAttrs
    -- a `range` check of its bits: the bounds are ground terms
    discard <| tryStep (evalStep (← `(tactic| simp only [BitVec.reduceOfInt, BitVec.reduceNeg, BitVec.reduceToNat,
      Nat.reduceLeDiff, Nat.reduceLTLE, Nat.not_lt_zero, decide_false, Bool.or_false,
      Bool.and_false, ↓reduceIte, ge_iff_le])))
    simpAfterStep
    gs'' := gs'' ++ (← getGoals)
  return gs''

/-- What an external call returns (`ExtEnv.result ext hist`, an arbitrary value: refinement
quantifies over the environment), once a check of it (its type, its return attributes) blocks
both sides: generalize it (every occurrence, so both sides keep the same value) and split it by
its form, so the checks evaluate (into `if`s on its bits, split next). -/
def trySplitExtResult : TacticM Bool := do
  let g0 ← getMainGoal
  let ok ← withOptions (fun o => o.setBool `llvm.inStep true) <| tryStep do
    let g ← getMainGoal
    let some e ← g.withContext do
        let tgt ← instantiateMVars (← g.getType)
        return tgt.find? fun e => e.isAppOfArity ``Semantics.ExtEnv.result 2 && !e.hasLooseBVars
      | failure
    -- the other sides' calls with the same history (as a term that may be written differently:
    -- both sides made the same calls, the event step's premise) become this one
    let g ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      let acc ← IO.mkRef (#[] : Array Expr)
      Lean.Meta.forEachExpr tgt fun x => do
        if x.isAppOfArity ``Semantics.ExtEnv.result 2 && !x.hasLooseBVars && x != e then
          unless (← acc.get).contains x do acc.modify (·.push x)
      let others ← acc.get
      let mut tgt := tgt
      for x in others do
        if ← withTransparency .default <| isDefEq x e then
          tgt := tgt.replace fun y => if y == x then some e else none
      g.replaceTargetDefEq tgt
    let nm := (← g.getDecl).lctx.getUnusedName `r_ext
    let (fvs, g') ← g.generalize #[{ expr := e, xName? := some nm }]
    let subs ← g'.cases fvs[0]!
    let mut out : List MVarId := []
    for sg in subs do
      setGoals [sg.mvarId]
      -- its bits: poison or a value (what its attribute checks look at)
      for f in sg.fields do
        if let .fvar fv := f then
          let g ← getMainGoal
          let ty ← g.withContext do instantiateMVars (← inferType f)
          if ty.isAppOf ``PoisonOr || ty.isAppOf ``IntW || ty.isAppOf ``FloatW then
            let nmV := (← g.getDecl).lctx.getUnusedName `r_ext_v
            let g ← g.rename fv nmV
            setGoals [g]
            let id := mkIdent nmV
            evalStep (← `(tactic| cases $id:ident using PoisonOr.casesOn'))
            break
      for gF in ← getGoals do
        setGoals [gF]
        out := out ++ (← splitExtResultCase)
    setGoals out
  if ok then
    recordStep g0 (← getGoals) "llvm_split_ext_result"
  return ok

/-- `llvm_split_ext_result`: generalize and case-split an external call result
    (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_split_ext_result" : tactic => do
  unless ← trySplitExtResult do
    throwError "llvm_split_ext_result: failed"

/-- A hypothesis `x = c` (or `c = x`) with `x` a local variable and `c` closed (what a branch or
`switch` split learned): substitute it, so the steps that depend on `x` evaluate. -/
def trySubstClosedEqs : TacticM Bool := do
  let g ← getMainGoal
  let hs ← g.withContext do
    let lctx ← getLCtx
    let mut out : Array FVarId := #[]
    for d in lctx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isAppOfArity ``Eq 3 then
        let a := t.getArg! 1
        let b := t.getArg! 2
        if (a.isFVar && !b.hasFVar && !b.hasMVar) || (b.isFVar && !a.hasFVar && !a.hasMVar) then
          out := out.push d.fvarId
    return out
  if hs.isEmpty then return false
  tryStep do
    let mut g := g
    for h in hs do
      let nm ← g.withContext do return (← h.getDecl).userName
      let gNext ← Lean.Meta.subst g h
      recordStep g [gNext] s!"subst {nm}"
      g := gNext
    replaceMainGoal [g]
    simpAfterStep

/-- The last resorts when no step lemma and no split applies: the generic interpreter step on the
source, then on the target; failing both, split a symbolic value into poison or a value, which may
let the interpreter step evaluate next time. -/
def stepLastResort (actX actY : NextAction) : TacticM Bool := do
  let isStep : NextAction → Bool := fun | .instr _ | .term _ => true | _ => false
  -- a configuration the inspection does not recognize: evaluate the value attributes it applies
  -- (e.g. a return attribute's check of a concrete value)
  let isUnknown : NextAction → Bool := fun | .unknown => true | _ => false
  if isUnknown actX || isUnknown actY then
    if ← trySimpProgress simpValueAttrs then return true
    if ← trySplitExtResult then return true
  if ← trySubstClosedEqs then return true
  let isAlloca : NextAction → Bool
    | .instr nm => nm == ``AST.Instruction.alloca
    | _ => false
  let canEmitEvent : NextAction → Bool
    | .instr nm => nm == ``AST.Instruction.call || nm == ``AST.Instruction.load ||
        nm == ``AST.Instruction.store
    | _ => false
  let tryEvent : TacticM Bool := do
    if ← stepByExec "event" then return true
    stepByExec "event-refined"
  -- When both sides are calls, try event matching before silent-step fallbacks so external calls
  -- don't waste two failing kernel checks (`left` and `right`) on every call.
  let bothCalls := match actX, actY with
    | .instr nX, .instr nY => nX == ``AST.Instruction.call && nY == ``AST.Instruction.call
    | _, _ => false
  if bothCalls then
    if ← tryEvent then return true
  if isStep actX && !isAlloca actX then
    if ← stepByExec "left" then return true
  if isStep actY && !isAlloca actY then
    if ← stepByExec "right" then
      symexecDebug fun _ => do return s!"lastResort: right ok, goals {← (← getGoals).mapM (·.getTag)}"
      return true
  -- both sides emit an event (e.g. volatile load/store, or a call not handled above)
  if !bothCalls && canEmitEvent actX && canEmitEvent actY then
    if ← tryEvent then return true
  if isStep actX || isStep actY then
    if ← trySplitOnePoisonOr then return true
    if ← trySplitStoredBit1 then return true
    -- a value stored as an `if` (a `getelementptr`'s overflow checks, ...) that the step needs
    return ← trySplitIte
  return false

/-- Evaluate the closed data layout and configuration of a refinement environment
(`(RefinementEnv.ofTopLevel m cfg).dl`, ...) in a goal to literals once: steps that depend on them
(a `getelementptr`'s index width, ...) then evaluate by simplification. -/
def normalizeEnvFields : TacticM Unit := do
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    let g' ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      let isField (e : Expr) : Bool :=
        (e.isAppOfArity ``RefinementEnv.dl 1 || e.isAppOfArity ``RefinementEnv.cfg 1) &&
          !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
      if (ty.find? isField).isNone then return g
      let ty' ← Lean.Meta.transform ty (pre := fun e => do
        if isField e then return .done (← withTransparency .default <| Lean.Meta.reduce e)
        return .continue)
      let g' ← g.replaceTargetDefEq ty'
      recordStep g [g'] "llvm_norm_env"
      return g'
    out := out ++ [g']
  setGoals out

/-- `llvm_norm_env`: evaluate closed `RefinementEnv.dl` / `RefinementEnv.cfg` projections
    in the goal (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_norm_env" : tactic => normalizeEnvFields

/-- One symbolic execution step on a `Config.IsRefinedBy` goal given its inspected actions. -/
def stepRefinementGoal (actX actY : NextAction) : TacticM Bool := do
  match actX, actY with
  | .halted, .halted => tryFinishHalted
  | _, _ =>
    if ← stepSourceAction actX then return true
    if ← stepTargetAction actY then return true
    -- Try nondeterministic `freeze` on `.poison`
    if ← tryStepFreezePoison actX actY then return true
    let needsSplit := match actX, actY with
      | .term ``AST.Terminator.condBr, _ | _, .term ``AST.Terminator.condBr
      | .term ``AST.Terminator.switch, _ | _, .term ``AST.Terminator.switch
      | .instr ``AST.Instruction.freeze, _ | _, .instr ``AST.Instruction.freeze
      | .unknown, _ | _, .unknown => true
      | _, _ => false
    let isUnk : NextAction → Bool := fun | .unknown => true | _ => false
    -- (`trySplitExtResult` runs only for an unknown side: a split here leaves its cases)
    if isUnk actX || isUnk actY then
      if ← trySplitExtResult then return true
    if needsSplit then
      if ← trySplitBranchValue actX actY then return true
      if ← trySplitSwitch actX actY then return true
      if ← trySplitOnePoisonOr then return true
      if ← trySplitOneBoolBv then return true
      if ← trySplitIte then return true
    stepLastResort actX actY

/-- Fuel-bounded symbolic execution loop on all open `Config.IsRefinedBy` goals. -/
def symexecLoop (fuel : Nat) : TacticM Unit := do
  match fuel with
  | 0 => return ()
  | fuel + 1 =>
    let goals ← getGoals
    if goals.isEmpty then return ()
    symexecDebug fun _ => do
      return s!"loop goals: {← goals.mapM fun g => do return s!"{← g.getTag}{if ← g.isAssigned then "*" else ""}"}"
    let mut anyProgress := false
    let mut remaining : List MVarId := []
    for g in goals do
      -- a goal can be solved as a side effect of solving another (shared metavariables)
      if ← g.isAssigned then continue
      setGoals [g]
      let tgt ← instantiateMVars (← getMainTarget)
      let progressed ←
        if tgt.isAppOf ``Config.IsRefinedBy && tgt.getAppArgs.size ≥ 3 then
          let (actX, actY) ← withMainContext do
            return (← inspectConfig tgt.getAppArgs[1]!, ← inspectConfig tgt.getAppArgs[2]!)
          -- a log appended as it happens (`LNL_SYMEXEC_LOG`; messages are only shown when the
          -- command ends, so they are lost when a run is cut short)
          symexecLog fun _ => do return s!"{← g.getTag}: {nextActionDesc actX} / {nextActionDesc actY}"
          stepRefinementGoal actX actY
        else if tgt.isAppOf `LeanNanoLlvm.Refinement.Config.Avoids && tgt.getAppArgs.size ≥ 3 then
          let act ← withMainContext (inspectConfig tgt.getAppArgs[1]!)
          stepAvoids act
        else
          pure false
      if progressed then
        anyProgress := true
        remaining := remaining ++ (← getGoals)
      else
        remaining := remaining ++ [g]
    setGoals remaining
    if anyProgress then
      symexecLoop fuel

/-- Re-attach any synthetic-opaque `Config.IsRefinedBy` goals created since `before` that were
    dropped from the goal list. -/
def recoverLostRefinementGoals (before : PersistentHashMap MVarId MetavarDecl) : TacticM Unit := do
  let goals ← getGoals
  let mut lost : List MVarId := []
  for (m, d) in (← getMCtx).decls do
    if before.contains m || goals.contains m then continue
    if !d.kind.isSyntheticOpaque then continue
    if (← m.isAssigned) || (← m.isDelayedAssigned) then continue
    if (← instantiateMVars d.type).isAppOf ``Config.IsRefinedBy then
      if (← IO.getEnv "LNL_SYMEXEC_LOST").isSome then IO.eprintln s!"LOST goal {d.userName}"
      lost := lost ++ [m]
  unless lost.isEmpty do setGoals (goals ++ lost)

/-- `llvm_symexec` symbolically executes deterministic silent instructions and terminators on
    source and target using O(1) AST head dispatch, handles symbolic `condBr`/`switch` branching
    and nondeterministic `freeze`, closes `.ub` / `unreachable` / `condBr poison` / `switch poison`
    goals immediately, and reduces `.halted` vs `.halted` to `RegisterValue.IsRefinedBy .id retX retY`. -/
elab "llvm_symexec" : tactic => do
  let before := (← getMCtx).decls
  let outer ← execFallbackUsed.get
  execFallbackUsed.set false
  discard <| tryStep normalizeEnvFields
  symexecLoop 128
  let used ← execFallbackUsed.get
  execFallbackUsed.set (outer || used)
  -- A refinement goal created by the run that is neither solved nor among the goals (dropped by
  -- a step that replaced the goal list) is put back, so it is reported as an unsolved goal.
  if used then
    recoverLostRefinementGoals before
  if (← IO.getEnv "LNL_SYMEXEC_STUCK").isSome then
    for g in ← getGoals do
      let tgt ← instantiateMVars (← g.getType)
      if tgt.isAppOf ``Config.IsRefinedBy && tgt.getAppArgs.size ≥ 3 then
        let (a, b) ← g.withContext do
          return (← inspectConfig tgt.getAppArgs[1]!, ← inspectConfig tgt.getAppArgs[2]!)
        IO.eprintln s!"SYMEXEC-STUCK src={nextActionDesc a} tgt={nextActionDesc b}"
end Tactics

end LeanNanoLlvm.Refinement
