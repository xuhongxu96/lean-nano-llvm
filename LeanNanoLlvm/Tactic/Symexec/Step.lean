import LeanNanoLlvm.Tactic.Symexec.Core

/-! # Symbolic Execution Stepping: Source/Target Dispatch, Halted Closing, and Branch/Switch Splitting -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

section Tactics

open Lean Meta Elab Tactic

/-- Step the source (`cX`) side based on its O(1)-inspected `NextAction`. -/
def stepSourceAction (act : NextAction) : TacticM Bool := do
  match act with
  | .ub =>
    tryStep (evalStep (← `(tactic| exact Config.IsRefinedBy.of_ub_left)))
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.intBinaryOp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.icmp then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.icmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.select then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.select_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.conversionOp then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.conversionOp_leaf_iff rfl rfl (by llvm_step; rfl) (fun _ => rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.floatUnaryOp then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.floatUnaryOp_leaf_iff rfl rfl (by llvm_step; rfl)
              (fun o => evalFloatUnaryExec_fneg_no_nsz _ rfl _ (by decide) _ o) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.freeze then
      tryStep do
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.freeze_bv_val rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        simpAfterStep
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.unreachable then
      tryStep (evalStep (← `(tactic| exact Config.IsRefinedBy.of_unreachable_left rfl rfl rfl)))
    else if nm == ``AST.Terminator.ret then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.ret_top_leaf_iff rfl rfl rfl rfl (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Terminator.retVoid then
      tryStep do
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.retVoid_top_iff rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep
    else if nm == ``AST.Terminator.br then
      tryStep do
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.br_det rfl rfl rfl))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else if nm == ``AST.Terminator.condBr then
      if ← tryStep (evalStep (← `(tactic|
          apply Config.IsRefinedBy.of_canAbort;
          apply Step.condBr_poison_canAbort rfl rfl rfl;
          (try llvm_step); (try rfl); done))) then
        return true
      tryStep do
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.condBr_val_det rfl rfl rfl))
        evalStep (← `(tactic| (llvm_step; rfl)))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else if nm == ``AST.Terminator.switch then
      if ← tryStep (evalStep (← `(tactic|
          apply Config.IsRefinedBy.of_canAbort;
          apply Step.switch_poison_canAbort rfl rfl rfl;
          (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done))) then
        return true
      tryStep do
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.switch_val_det rfl rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        -- the cases a symbolic scrutinee was split against (`trySplitSwitch`: `h_sw*`)
        let hsw ← withMainContext do
          let lctx ← getLCtx
          return lctx.foldl (init := #[]) fun acc d =>
            if !d.isImplementationDetail && d.userName.toString.startsWith "h_sw" then
              acc.push (mkIdent d.userName) else acc
        -- `c ≠ b` as `(c == b) = false`, the form `List.find?`'s test takes
        let hswT ← hsw.mapM fun h => `(term| beq_false_of_ne $h)
        evalStep (← `(tactic| (simp [AST.Definition.findBlock?, List.find?, bitvec_ofInt_ofNat,
          bitvec_ofInt_negSucc, beq_iff_eq, $[$hswT:term],*]; rfl)))
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else return false
  | _ => return false

/-- The lemmas that step the universally quantified side of a goal: the target of a refinement
`Config.IsRefinedBy ids cX cY`, or the source of a refutation `Config.Avoids ids c trY vY memY`
(`LeanNanoLlvm.Refinement.Disprove.Avoids`). Both take every step of the side's configuration,
in the shape of the `Step.*_iff` characterisations. -/
structure ForallSide where
  /-- `(∀ ev c', Step c ev c' ↔ ev = none ∧ c' = c1) → P c1 → P c` -/
  detStep : Name := ``Config.IsRefinedBy.of_det_step_right
  /-- `freeze` of poison: `(∀ b, ... → P (c with b)) → P c` -/
  freezePoison : Name := ``Config.IsRefinedBy.of_freeze_poison_right

/-- Step the target (`cY`) side (or, with `side`, the configuration of an `Avoids` goal) based on
its O(1)-inspected `NextAction`. -/
def stepTargetAction (act : NextAction) (side : ForallSide := {}) : TacticM Bool := do
  let det := mkIdent side.detStep
  match act with
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.intBinaryOp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.icmp then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.icmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.select then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.select_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.conversionOp then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.conversionOp_leaf_iff rfl rfl (by llvm_step; rfl) (fun _ => rfl)) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.floatUnaryOp then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.floatUnaryOp_leaf_iff rfl rfl (by llvm_step; rfl)
              (fun o => evalFloatUnaryExec_fneg_no_nsz _ rfl _ (by decide) _ o)) ?_))
        simpAfterStep
    else if nm == ``AST.Instruction.freeze then
      tryStep do
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.freeze_bv_val_iff rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        simpAfterStep
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.ret then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.ret_top_leaf_iff rfl rfl rfl rfl (by llvm_step; rfl)) ?_))
        simpAfterStep
    else if nm == ``AST.Terminator.retVoid then
      tryStep do
        evalStep (← `(tactic|
          refine $det:ident
            (Step.retVoid_top_iff rfl rfl rfl rfl) ?_))
        simpAfterStep
    else if nm == ``AST.Terminator.br then
      tryStep do
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.br_det_iff rfl rfl rfl))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else if nm == ``AST.Terminator.condBr then
      tryStep do
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.condBr_val_det_iff rfl rfl rfl))
        evalStep (← `(tactic| ((try llvm_step); rfl)))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else if nm == ``AST.Terminator.switch then
      tryStep do
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.switch_val_det_iff rfl rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        -- the cases a symbolic scrutinee was split against (`trySplitSwitch`: `h_sw*`)
        let hsw ← withMainContext do
          let lctx ← getLCtx
          return lctx.foldl (init := #[]) fun acc d =>
            if !d.isImplementationDetail && d.userName.toString.startsWith "h_sw" then
              acc.push (mkIdent d.userName) else acc
        -- `c ≠ b` as `(c == b) = false`, the form `List.find?`'s test takes
        let hswT ← hsw.mapM fun h => `(term| beq_false_of_ne $h)
        evalStep (← `(tactic| (simp [AST.Definition.findBlock?, List.find?, bitvec_ofInt_ofNat,
          bitvec_ofInt_negSucc, beq_iff_eq, $[$hswT:term],*]; rfl)))
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep
    else return false
  | _ => return false

/-- Try to finish a halted-vs-halted goal. -/
def tryFinishHalted : TacticM Bool := do
  let s ← saveState
  try
    evalStep (← `(tactic| apply Config.IsRefinedBy.of_halted_same_mem))
    return true
  catch _ =>
    restoreState s
    let s2 ← saveState
    -- memories with the same objects (a `ptrtoint` exposed a provenance on one side, ...)
    try
      evalStep (← `(tactic| refine Config.IsRefinedBy.of_halted_same_objects ?_ ?_))
      -- the objects' equation closed outright (no error recovery: a failure must not admit it)
      let gs ← expectGoalsAtLeast 1 "tryFinishHalted: no goal"
      let hobj := gs.head!
      setGoals [hobj]
      let closed ← withoutRecover <| Term.withoutErrToSorry <| (do
        evalStep (← `(tactic|
          first
          | rfl
          | (simp only [MemoryState.exposeProvenance_objects]; done)))
        pure (← getGoals).isEmpty) <|> pure false
      unless closed do throwError "tryFinishHalted: the memories' objects differ"
      setGoals gs.tail
      return true
    catch _ => restoreState s2
    -- memories differing by the environment's writes after refined calls (`ExtEnv.Monotone`):
    -- the value, then the memories (without the `dead_on_return` writes of calls that have no
    -- such argument) by `MemoryState.WriteRel`; each goal closed outright (no error recovery: a
    -- goal left open fails the attempt)
    try
      evalStep (← `(tactic| refine Config.IsRefinedBy.of_halted ?_ ?_))
      let gs ← expectGoalsAtLeast 2 "tryFinishHalted: unexpected goals"
      let hret := gs[0]!
      let hmem := gs[1]!
      let close (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
        setGoals [g]
        withoutRecover <| Term.withoutErrToSorry <| (do tac; pure (← getGoals).isEmpty) <|> pure false
      let okV ← close hret (evalStep (← `(tactic|
        first
        | exact trivial
        | exact RegisterValue.IsRefinedBy.refl _)))
      unless okV do throwError "tryFinishHalted: values"
      let okM ← close hmem (do
        discard <| tryStep (evalStep (← `(tactic| simp (config := { decide := true }) only
          [deadOnReturnWrites_eq_nil_of_noPtr, deadOnReturnWrites_eq_nil, List.foldl_nil])))
        -- the hypothesis `llvm_intro` names `hmono` (unhygienic: spliced, not quoted)
        let hmonoW := mkIdent `hmono.writes
        evalStep (← `(tactic|
          refine (MemoryState.WriteRel.writes rfl (MemoryState.WriteRel.refl _)
            ($hmonoW:ident _ _ _ ?_)).isRefinedBy _))
        evalStep (← `(tactic|
          (simp [ExtHistIsRefinedBy, ExtCall.IsRefinedBy, TraceEvent.IsRefinedBy,
            RegisterValue.IsRefinedByList, RegisterValue.IsRefinedBy, SeenIsRefinedBy, SeenObjsIsRefinedBy, ViewsIsRefinedBy, OptViewIsRefinedBy,
            PoisonOr.IsRefinedBy, MachineState.extSeen, RegisterValue.ptrIdsList,
            RegisterValue.ptrIds, simp_llvm, BitVec.sub_sdiv_mul_eq_srem,
            BitVec.sub_udiv_mul_eq_umod]; done))))
      unless okM do throwError "tryFinishHalted: memories"
      setGoals []
      return true
    catch e =>
      symexecLog fun _ => do return s!"  halted (refined writes) failed: {(← e.toMessageData.toString).take 400}"
      restoreState s2
    tryStep (evalStep (← `(tactic| apply Config.IsRefinedBy.of_halted)))

/-- Evaluate value attributes (`applySingleAttrPure`) left in the goal once their value is
concrete enough: after an argument is split into `.poison`/`.value`, or a `range` condition is
decided. Only runs when the goal mentions `applySingleAttrPure` (the simp is not free on large
goals). -/
def simpValueAttrs : TacticM Unit := do
  let hasAttr ← withMainContext do
    return ((← instantiateMVars (← getMainTarget)).find? (·.isConstOf ``applySingleAttrPure)).isSome
  if hasAttr then
    discard <| tryStep (evalStep (← `(tactic| simp only [applySingleAttrPure_noundef_bv_value,
      applySingleAttrPure_noundef_bv_poison, applySingleAttrPure_range_bv_value,
      applySingleAttrPure_range_bv_poison, except_bind_ok, except_bind_error])))

/-- Try splitting a single `PoisonOr` hypothesis (used when symbolic `condBr`, `freeze`, or
    `evalDivRemUB` needs to inspect whether a symbolic operand is `.poison` or `.value`). -/
def trySplitOnePoisonOr : TacticM Bool := do
  let target? ← withMainContext do
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if ty.isAppOf ``PoisonOr || ty.isAppOf ``IntW || ty.isAppOf ``FloatW then
          return some decl.userName
    return none
  if let some nm := target? then
    let id := mkIdent nm
    evalStep (← `(tactic| cases $id:ident using PoisonOr.casesOn'))
    let mut gs ← getGoals
    -- `casesOn'` yields `[poison, value]`; the value keeps the argument's name.
    if let [gp, gv] := gs then
      setGoals [gv]
      if ← tryStep (evalStep (← `(tactic| rename_i $id:ident))) then
        gs := [gp] ++ (← getGoals)
    let mut out : List MVarId := []
    for g in gs do
      setGoals [g]
      -- parameter attributes become evaluable once the argument is `.poison` or `.value`
      simpValueAttrs
      discard <| tryStep (evalStep (← `(tactic| llvm_simp)))
      simpAfterStep
      out := out ++ (← getGoals)
    setGoals out
    return true
  return false

theorem bitvec1_eq_zero_or_one (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  rcases b with ⟨⟨v, hv⟩⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

/-- Try splitting a symbolic `BitVec 1` hypothesis (`0#1` vs `1#1`) for `condBr`. -/
def trySplitOneBoolBv : TacticM Bool := do
  let target? ← withMainContext do
    let lctx ← getLCtx
    for decl in lctx do
      if !decl.isImplementationDetail then
        let ty ← instantiateMVars decl.type
        if ty.isAppOf ``BitVec && ty.getAppArgs.size == 1 then
          if ty.getAppArgs[0]! == mkNatLit 1 then
            return some decl.userName
    return none
  if let some nm := target? then
    let id := mkIdent nm
    return ← tryStep do
      evalStep (← `(tactic|
        rcases bitvec1_eq_zero_or_one $id:ident with h_bv1_eq | h_bv1_eq <;> subst h_bv1_eq))
      let gs ← getGoals
      let mut out : List MVarId := []
      for g in gs do
        setGoals [g]
        discard <| tryStep (evalStep (← `(tactic| llvm_simp)))
        simpAfterStep
        out := out ++ (← getGoals)
      setGoals out
  return false

/-- The value a `condBr` on side `source` (or the target) branches on, as computed by the step
    lemma's own operand evaluation. Returns it only when it is symbolic (mentions free variables),
    i.e. when the branch cannot be decided. -/
def condBrValue? (source : Bool) (side : ForallSide := {}) : TacticM (Option Expr) := do
  let det := mkIdent side.detStep
  let s ← saveState
  let r ← try
      if source then
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.condBr_val_det rfl rfl rfl))
      else
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.condBr_val_det_iff rfl rfl rfl))
      let hcondTy ← (← getMainGoal).getType
      evalStep (← `(tactic| ((try llvm_step); rfl)))
      -- `hcond : evalPureLeafExp? ... = some (.ok (.bv 1 (.value b)))`: read `b` from the rhs.
      let rhs := (← instantiateMVars hcondTy).appArg!
      pure ((rhs.find? (·.isAppOfArity ``PoisonOr.value 2)).map (·.appArg!))
    catch _ => pure none
  restoreState s
  match r with
  | some e => return if e.hasFVar && !e.hasMVar then some e else none
  | none => return none

/-- Case-split the goal on a symbolic `BitVec 1` value `e` (`e = 0#1 ∨ e = 1#1`), rewriting `e` in
the goal so the step that depends on it can evaluate, and keeping the case as a named hypothesis. -/
def splitOnBit1 (e : Expr) : TacticM Bool := do
  let s ← saveState
  try
    let g0 ← getMainGoal
    let nm := (← g0.getDecl).lctx.getUnusedName `h_br
    let hId := mkIdent nm
    let (hTy, hVal) ← g0.withContext do
      let val := mkApp (mkConst ``bitvec1_eq_zero_or_one) e
      pure (← inferType val, val)
    let g ← g0.assert nm hTy hVal
    let (_, g) ← g.intro1P
    recordStep g0 [g] s!"have {nm} := bitvec1_eq_zero_or_one ({← g0.withContext (ppExpr e)})"
    setGoals [g]
    evalStep (← `(tactic| rcases $hId:ident with $hId:ident | $hId:ident))
    let gs ← getGoals
    let mut out : List MVarId := []
    for sg in gs do
      setGoals [sg]
      evalStep (← `(tactic| simp only [$hId:ident]))
      discard <| tryStep (evalStep (← `(tactic|
        simp only [bitvec_ofBool_eq_zero, bitvec_ofBool_eq_one, bne_eq_false_iff_eq, bne_iff_ne,
          beq_eq_false_iff_ne, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff,
          Bool.or_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
          decide_eq_false_iff_not] at $hId:ident)))
      -- Prune immediately if the new branch condition contradicts an earlier one.
      if ← tryStep (evalStep (← `(tactic| contradiction))) then
        continue
      -- Drop the new hypothesis if an earlier one already states the same fact.
      discard <| tryStep do
        let g ← getMainGoal
        let mut dup := false
        if let some d ← g.withContext (return (← getLCtx).findFromUserName? nm) then
          dup ← g.withContext do
            (← getLCtx).anyM fun d' => do
              if d'.fvarId == d.fvarId || d'.isImplementationDetail then return false
              withReducible (isDefEq d'.type d.type)
        if dup then evalStep (← `(tactic| clear $hId:ident))
      simpAfterStep
      out := out ++ (← getGoals)
    setGoals out
    return true
  catch _ =>
    restoreState s
    return false


/-- When a `condBr` is stuck because its condition is a symbolic `i1` value `e`, case-split on
    `e = 0#1 ∨ e = 1#1`, rewrite `e` in the goal so the branch can be taken, and keep the case as
    a named hypothesis (normalized from `BitVec.ofBool b = _` to a statement about `b`). -/
def trySplitBranchValue (actX actY : NextAction) (side : ForallSide := {}) : TacticM Bool := do
  let isCondBr : NextAction → Bool
    | .term nm => nm == ``AST.Terminator.condBr
    | _ => false
  let mut e? : Option Expr := none
  if isCondBr actX then e? ← condBrValue? true
  if e?.isNone && isCondBr actY then e? ← condBrValue? false side
  let some e := e? | return false
  splitOnBit1 e

/-- The scrutinee of a `switch` the source (or target) is about to take, as a symbolic
`BitVec w` (read off the step lemma's premise, like `condBrValue?`), with the case values (the
terminator's, a closed list). -/
def switchValue? (source : Bool) (side : ForallSide := {}) :
    TacticM (Option (Expr × Nat × List Int)) := do
  let det := mkIdent side.detStep
  let s ← saveState
  let r ← try
      if source then
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.switch_val_det rfl rfl rfl))
      else
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.switch_val_det_iff rfl rfl rfl))
      -- the premise `evalPureLeafExp? ... = some (.ok (.bv ?w (.value ?b)))`, by evaluation
      let gs ← getGoals
      let mut hcond? : Option MVarId := none
      for g in gs do
        let t ← instantiateMVars (← g.getType)
        if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOf ``evalPureLeafExp? then
          hcond? := some g; break
      let hcond := hcond?.getD gs.head!
      let hcondTy ← instantiateMVars (← hcond.getType)
      setGoals [hcond]
      evalStep (← `(tactic|
        first
        | rfl
        | ((try llvm_step); exact ⟨rfl, HEq.rfl⟩)))
      let rhs := (← instantiateMVars hcondTy).appArg!
      let b := ((rhs.find? (·.isAppOfArity ``PoisonOr.value 2)).map (·.appArg!)).getD rhs
      let w? ← hcond.withContext do
        let bTy ← whnfR (← inferType b)
        let wE ← whnf (bTy.getArg! 0)
        pure wE.rawNatLit?
      let some w := w? | pure none
      pure (some (b, w))
    catch e =>
      symexecLog fun _ => do return s!"  switchValue? failed: {(← e.toMessageData.toString).take 3000}"
      pure none
  restoreState s
  let some (b, w) := r | return none
  unless b.hasFVar && !b.hasMVar do return none
  let g ← getMainGoal
  let cases? ← g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let c := ty.getArg! (if source then 1 else 2)
    let some term := (c.find? fun x => x.isAppOfArity ``AST.Terminator.switch 4) | return none
    let casesE := term.getArg! 3
    try
      let cs ← unsafe evalExpr (List (Int × AST.BlockId))
        (mkApp (mkConst ``List [0]) (← mkAppM ``Prod #[mkConst ``Int, mkConst ``AST.BlockId])) casesE
      return some (cs.map (·.1))
    catch e =>
      symexecLog fun _ => do return s!"  switch cases failed: {(← e.toMessageData.toString).take 300}"
      return none
  let some cases := cases? | return none
  return some (b, w, cases)

/-- Split a goal on the symbolic scrutinee `b : BitVec w` of a `switch` against its case values:
`b = c₁` (substituted), `b ≠ c₁ ∧ b = c₂`, ..., and the default with every `b ≠ cᵢ` kept as a
hypothesis (`h_sw*`, which the `switch` step uses to pick the default). -/
def trySplitSwitch (actX actY : NextAction) : TacticM Bool := do
  let isSwitch : NextAction → Bool
    | .term nm => nm == ``AST.Terminator.switch
    | _ => false
  let mut r? : Option (Expr × Nat × List Int) := none
  if isSwitch actX then r? ← switchValue? true
  if r?.isNone && isSwitch actY then r? ← switchValue? false
  let some (b, w, cases) := r? | return false
  if cases.isEmpty then return false
  -- already split against its cases (an `h_sw` hypothesis about it): nothing new to split
  let already ← withMainContext do
    let lctx ← getLCtx
    return lctx.any fun d => d.userName.toString.startsWith "h_sw" && (d.type.find? (· == b)).isSome
  if already then return false
  tryStep do
    let mut pending : MVarId := ← getMainGoal
    let mut out : List MVarId := []
    for k in cases do
      let (posG, negG) ← pending.withContext do
        let c ← mkAppM ``BitVec.ofInt #[mkNatLit w, toExpr k]
        -- `c = b`: the orientation of the `switch`'s case test (`BitVec.ofInt w cv == bv`)
        let prop ← mkEq c b
        let nm := (← pending.getDecl).lctx.getUnusedName `h_sw
        let (bp, bn) ← pending.byCases prop nm
        recordStep pending [bp.mvarId, bn.mvarId] s!"by_cases {nm} : {← pending.withContext (ppExpr prop)}"
        -- equal: the scrutinee is the case value
        let gp ← if b.isFVar then
            try
              let gSubst ← Lean.Meta.subst bp.mvarId bp.fvarId
              recordStep bp.mvarId [gSubst] s!"subst {nm}"
              pure gSubst
            catch _ => pure bp.mvarId
          else pure bp.mvarId
        -- the case value in the form the `switch` step's simp gives it
        setGoals [bn.mvarId]
        let hn := mkIdent nm
        discard <| tryStep (evalStep (← `(tactic| simp [bitvec_ofInt_ofNat, bitvec_ofInt_negSucc] at $hn:ident)))
        pure (gp, (← getMainGoal))
      setGoals [posG]
      simpAfterStep
      out := out ++ (← getGoals)
      pending := negG
    out := out ++ [pending]
    setGoals out

/-- Handle nondeterministic `freeze` on `.poison` (peeling target via `of_freeze_poison_right` first,
    then matching source via `freeze_bv_poison_step`). -/
def tryStepFreezePoison (actX actY : NextAction) (side : ForallSide := {}) : TacticM Bool := do
  let frz := mkIdent side.freezePoison
  -- 1. If target is `freeze` on `.poison`, peel target universally first
  if let .instr nmY := actY then
    if nmY == ``AST.Instruction.freeze then
      let s ← saveState
      try
        let bId := mkIdent `b_frz
        let hmId := mkIdent `hmode_frz
        evalStep (← `(tactic| apply $frz:ident rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        evalStep (← `(tactic| intro $bId:ident $hmId:ident))
        simpAfterStep
        return true
      catch _ =>
        restoreState s
  -- 2. If source is `freeze` on `.poison`, step source using `b_frz` / `hmode_frz` if present, else `0`
  if let .instr nmX := actX then
    if nmX == ``AST.Instruction.freeze then
      let s1 ← saveState
      try
        let bId := mkIdent `b_frz
        let hmId := mkIdent `hmode_frz
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| refine Step.freeze_bv_poison_step rfl rfl ?_ $bId:ident $hmId:ident))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        simpAfterStep
        return true
      catch _ =>
        restoreState s1
        let s2 ← saveState
        try
          evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
          evalStep (← `(tactic| apply Step.freeze_bv_poison_zero rfl rfl))
          focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
          simpAfterStep
          return true
        catch _ =>
          restoreState s2
  return false
end Tactics

end LeanNanoLlvm.Refinement
