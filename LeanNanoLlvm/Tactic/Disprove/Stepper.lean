import Lean
import LeanNanoLlvm.Refinement.Refutation.Lemmas
import LeanNanoLlvm.Refinement.Refutation.Reloc
import LeanNanoLlvm.Refinement.Refutation.OracleRun
import LeanNanoLlvm.Tactic.Disprove.Search
import LeanNanoLlvm.Refinement.Refutation.Avoids
import LeanNanoLlvm.Tactic.Disprove.Options
import LeanNanoLlvm.Tactic.Symexec
import Std.Tactic.BVDecide

/-! # Kernel-Pure Concrete Stepper for `llvm_disprove`

Given a concrete witness, steps both programs symbolically and closes the refutation goal
with the lemmas from `LeanNanoLlvm.Refinement.Disprove.Lemmas`. -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm AST Semantics
open Lean Elab Tactic Meta

/-- A debugging line on standard error (`LNL_DISPROVE_DEBUG`); unlike a message, it survives
`restoreState`. -/
private def dbgLog (m : MessageData) : MetaM Unit := do
  let line ← m.toString
  IO.eprintln line
  -- elaboration captures standard error until the command ends: `LNL_DISPROVE_TRACE` names a file
  -- the lines are appended to as they happen
  if let some f ← IO.getEnv "LNL_DISPROVE_TRACE" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {line.take 6000}"

/-- Add a closed theorem checked by the kernel only (no elaboration-side processing of its
possibly large proof term). The check is synchronous: with asynchronous elaboration a rejected
certificate would only be logged (and the theorem added as an axiom), so the tactic could not fall
back to another proof. -/
private def kernelTheorem (type value : Expr) : MetaM Expr := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then throwError "kernelTheorem: metavariables in the certificate"
  withOptions (fun o => o.setBool `Elab.async false) do
    return mkConst (← mkAuxLemma [] type value (cache := false))

/-! ## Section 3: Kernel-Pure Concrete Stepper for Refutation Goals -/

def quoteRegisterValue : RegisterValue → Expr
  | .bv w .poison =>
    mkApp2 (mkConst ``RegisterValue.bv) (mkNatLit w)
      (mkApp (mkConst ``PoisonOr.poison) (mkApp (mkConst ``BitVec) (mkNatLit w)))
  | .bv w (.value bv) =>
    let bvExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit bv.toNat)
    mkApp2 (mkConst ``RegisterValue.bv) (mkNatLit w)
      (mkApp2 (mkConst ``PoisonOr.value) (mkApp (mkConst ``BitVec) (mkNatLit w)) bvExpr)
  | .float ft v =>
    let ftE := mkConst (match ft with
      | .half => ``AST.FloatType.half | .bfloat => ``AST.FloatType.bfloat
      | .float => ``AST.FloatType.float | .double => ``AST.FloatType.double
      | .x86_fp80 => ``AST.FloatType.x86_fp80 | .fp128 => ``AST.FloatType.fp128
      | .ppc_fp128 => ``AST.FloatType.ppc_fp128)
    let fmtE := mkApp (mkConst ``AST.FloatType.format) ftE
    let tyE := mkApp (mkConst ``IEEEFloat) fmtE
    let valE := match v with
      | .poison => mkApp (mkConst ``PoisonOr.poison) tyE
      | .value x =>
        mkApp2 (mkConst ``PoisonOr.value) tyE (mkApp2 (mkConst ``IEEEFloat.ofNatBits) fmtE (mkNatLit x.bits.toNat))
    mkApp2 (mkConst ``RegisterValue.float) ftE valE
  | _ => mkConst ``RegisterValue.void

def quoteRegisterValueList (vs : List RegisterValue) : Expr :=
  let ty := mkConst ``RegisterValue
  vs.foldr (fun v acc => mkApp3 (mkConst ``List.cons [levelZero]) ty (quoteRegisterValue v) acc)
    (mkApp (mkConst ``List.nil [levelZero]) ty)

/-- An event as a literal: an external call whose arguments are integers or floats and that sees
no memory (`none` for others). -/
def quoteTraceEvent? : TraceEvent → Option Expr
  | .externalCall n args seen =>
    if !seen.objs.isEmpty || !seen.views.all Option.isNone ||
        !args.all (fun | .bv .. | .float .. => true | _ => false) then none
    else
      let objTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``AllocId)
        (mkApp (mkConst ``Array [0]) (mkConst ``MemByte))
      let viewTy := mkApp (mkConst ``Option [0]) (mkConst ``ArgView)
      let views := seen.views.foldr (fun _ acc =>
          mkApp3 (mkConst ``List.cons [0]) viewTy (mkApp (mkConst ``Option.none [0]) (mkConst ``ArgView)) acc)
        (mkApp (mkConst ``List.nil [0]) viewTy)
      some (mkApp3 (mkConst ``TraceEvent.externalCall) (mkStrLit n) (quoteRegisterValueList args)
        (mkApp2 (mkConst ``Seen.mk) (mkApp (mkConst ``List.nil [0]) objTy) views))
  | _ => none

def quoteTrace? (tr : List TraceEvent) : Option Expr := do
  let ty := mkConst ``TraceEvent
  tr.foldrM (fun e acc => do
      pure (mkApp3 (mkConst ``List.cons [levelZero]) ty (← quoteTraceEvent? e) acc))
    (mkApp (mkConst ``List.nil [levelZero]) ty)

/-- Inspect the two `Config` arguments of `⊢ ¬ Config.IsRefinedBy callerIds cX cY`. -/
private def getNotRefinedConfigs : TacticM (Option (Expr × Expr)) := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  if tgt.isAppOfArity ``Not 1 then
    let inner := tgt.appArg!
    if inner.isAppOfArity ``Config.IsRefinedBy 3 then
      return some (inner.getArg! 1, inner.getArg! 2)
  return none

private inductive ConcreteAction
  | halted
  | ub
  | instr (name : Name)
  | term (name : Name)
  | unknown

private def inspectConcreteConfig (c : Expr) : TacticM ConcreteAction := do
  let c ← whnf c
  if c.isAppOf ``Config.halted then return .halted
  if c.isAppOf ``Config.ub then return .ub
  if !c.isAppOf ``Config.running then return .unknown
  let st ← whnf c.appArg!
  if !st.isAppOf ``MachineState.mk then return .unknown
  let frames ← whnf (st.getArg! 0)
  if !frames.isAppOf ``List.cons then return .unknown
  let frame ← whnf (frames.getArg! 1)
  if !frame.isAppOf ``CallFrame.mk then return .unknown
  let rem ← whnf (frame.getArg! 2)
  if rem.isAppOf ``List.cons then
    let pair ← whnf (rem.getArg! 1)
    if pair.isAppOf ``Prod.mk then
      let ins ← whnf (pair.getArg! 3)
      if let some nm := ins.getAppFn.constName? then
        return .instr nm
  else if rem.isAppOf ``List.nil then
    let termPair ← whnf (frame.getArg! 3)
    if termPair.isAppOf ``Prod.mk then
      let term ← whnf (termPair.getArg! 3)
      if let some nm := term.getAppFn.constName? then
        return .term nm
  return .unknown

/-- When set, the stepper also evaluates the concrete operations bound in registers
(`simp_llvm`, BitVec literals), so that values computed in one block can decide branches later
(loops). Used by the second pass of `proveDisproofWithExpr`. -/
initialize strongConcreteSimp : IO.Ref Bool ← IO.mkRef false

private def simpConcreteStep : TacticM Unit := do
  if ← strongConcreteSimp.get then
    try
      evalTactic (← `(tactic|
        simp (config := { decide := true }) only [simp_step, simp_llvm,
          bitvec_ofInt_ofNat, bitvec_ofInt_neg, bitvec_ofInt_negSucc,
          BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceMul,
          BitVec.reduceULT, BitVec.reduceSLT, BitVec.reduceULE, BitVec.reduceSLE,
          AST.LlvmType.scalarType, AST.FastMathFlags.any,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
          beq_self_eq_true, Config.ofError]))
    catch _ => pure ()
    return
  try
    evalTactic (← `(tactic|
      simp only [simp_step,
        bitvec_ofInt_ofNat, bitvec_ofInt_neg, bitvec_ofInt_negSucc,
        BitVec.ofNat_eq_ofNat,
        AST.LlvmType.scalarType, AST.FastMathFlags.any,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        beq_self_eq_true, Config.ofError]))
  catch _ => pure ()

private def solveConcretePhis : Nat → TacticM Unit
  | 0 => pure ()
  | fuel + 1 => do
    let s ← saveState
    try
      evalTactic (← `(tactic| exact fun _ => EvalPhis.nil_iff))
    catch _ =>
      restoreState s
      evalTactic (← `(tactic| intro res_phi; apply EvalPhis.cons_leaf_iff))
      evalTactic (← `(tactic| (simp [List.find?, -Prod.mk.injEq, -Option.some.injEq]; rfl)))
      evalTactic (← `(tactic| ((try llvm_step); rfl)))
      solveConcretePhis fuel

/-- Step the source (`cX`) deterministically in `⊢ ¬ Config.IsRefinedBy ids cX cY`. -/
private def stepConcreteLeft (act : ConcreteAction) : TacticM Bool := do
  match act with
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.intBinaryOp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.icmp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.icmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.select then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.select_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.conversionOp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.conversionOp_leaf_iff rfl rfl (by llvm_step; rfl) (fun _ => rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.extractvalue then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.extractvalue_leaf_iff rfl rfl (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.fcmp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.fcmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (fun _ => ⟨_, rfl⟩)) ?_))
        simpConcreteStep; return true
      catch e =>
        restoreState s
        if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTFCMP {e.toMessageData}"
        return false
    else if nm == ``AST.Instruction.call then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          first
          | refine Config.IsRefinedBy.not_of_det_step_left
              (Step.call_intrinsic_leaf_iff rfl rfl
                (by first | rfl | (simp [leafCallArgs?, simp_step]; rfl))
                rfl rfl rfl (fun _ => ⟨_, rfl⟩)) ?_
          | refine Config.IsRefinedBy.not_of_det_step_left
              (Step.call_intrinsic_leaf_err_iff rfl rfl
                (by first | rfl | (simp [leafCallArgs?, simp_step]; rfl))
                rfl rfl (fun _ => rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.freeze then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.freeze_bv_val_iff rfl rfl (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.ret then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left
            (Step.ret_top_leaf_iff rfl rfl rfl rfl (by llvm_step; rfl)) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.retVoid then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_det_step_left (Step.retVoid_top_iff rfl rfl rfl rfl) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.br then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_det_step_left))
        evalTactic (← `(tactic| apply Step.br_det_iff rfl rfl rfl))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.condBr then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_det_step_left))
        evalTactic (← `(tactic| apply Step.condBr_val_det_iff rfl rfl rfl))
        evalTactic (← `(tactic| ((try llvm_step); rfl)))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.switch then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_det_step_left))
        evalTactic (← `(tactic| apply Step.switch_val_det_iff rfl rfl rfl))
        evalTactic (← `(tactic| ((try llvm_step); rfl)))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?, List.find?, bitvec_ofInt_ofNat, bitvec_ofInt_negSucc]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else return false
  | _ => return false

/-- Step the target (`cY`) in `⊢ ¬ Config.IsRefinedBy ids cX cY` (or close if `cY` aborts while
    `cX` is halted). -/
private def stepConcreteRight (actL actR : ConcreteAction) : TacticM Bool := do
  match actR with
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.intBinaryOp_leaf_iff rfl rfl (by (try llvm_step); rfl) (by (try llvm_step); rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.icmp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.icmp_leaf_iff rfl rfl (by (try llvm_step); rfl) (by (try llvm_step); rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.select then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.select_leaf_iff rfl rfl (by (try llvm_step); rfl) (by (try llvm_step); rfl) (by (try llvm_step); rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.conversionOp then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.conversionOp_leaf_iff rfl rfl (by (try llvm_step); rfl) (fun _ => rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.freeze then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.freeze_bv_val_iff rfl rfl (by (try llvm_step); rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.ret then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.ret_top_leaf_iff rfl rfl rfl rfl (by (try llvm_step); rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.retVoid then
      let s ← saveState
      try
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_step_right
            ((Step.retVoid_top_iff rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩) ?_))
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.br then
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_step_right))
        evalTactic (← `(tactic| apply Step.br_det rfl rfl rfl))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.condBr then
      if match actL with | .halted => true | _ => false then
        let sUb ← saveState
        try
          evalTactic (← `(tactic|
            apply Config.IsRefinedBy.not_of_halted_left_canAbort_right;
            apply Step.condBr_poison_canAbort rfl rfl rfl;
            (try llvm_step); (try rfl); done))
          return true
        catch _ => restoreState sUb
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_step_right))
        evalTactic (← `(tactic| apply Step.condBr_val_det rfl rfl rfl))
        evalTactic (← `(tactic| ((try llvm_step); rfl)))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.switch then
      if match actL with | .halted => true | _ => false then
        let sUb ← saveState
        try
          evalTactic (← `(tactic|
            apply Config.IsRefinedBy.not_of_halted_left_canAbort_right;
            apply Step.switch_poison_canAbort rfl rfl rfl;
            (try llvm_step); (try rfl); done))
          return true
        catch _ => restoreState sUb
      let s ← saveState
      try
        evalTactic (← `(tactic| apply Config.IsRefinedBy.not_of_step_right))
        evalTactic (← `(tactic| apply Step.switch_val_det rfl rfl rfl))
        evalTactic (← `(tactic| ((try llvm_step); rfl)))
        evalTactic (← `(tactic| (simp [AST.Definition.findBlock?, List.find?, bitvec_ofInt_ofNat, bitvec_ofInt_negSucc]; rfl)))
        evalTactic (← `(tactic| (simp only [splitPhis]; rfl)))
        solveConcretePhis 16
        simpConcreteStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.unreachable then
      if match actL with | .halted => true | _ => false then
        let sUb ← saveState
        try
          evalTactic (← `(tactic|
            exact Config.IsRefinedBy.not_of_halted_left_canAbort_right
              (Or.inl ⟨[], "unreachable", StarStep.single ((Step.unreachable_iff rfl rfl rfl).mpr ⟨rfl, rfl⟩)⟩)))
          return true
        catch _ => restoreState sUb
      return false
    else return false
  | _ => return false

/-- Step both concrete configurations until halted/UB, then close the contradiction. -/
private def runConcreteRefutation (fuel : Nat) : TacticM Unit := do
  match fuel with
  | 0 => pure ()
  | n + 1 =>
    if (← getGoals).isEmpty then return ()
    let some (cX, cY) ← getNotRefinedConfigs | return ()
    let actL ← inspectConcreteConfig cX
    let actR ← inspectConcreteConfig cY
    match actL, actR with
    | .halted, .ub =>
      evalTactic (← `(tactic| exact Config.IsRefinedBy.not_of_halted_ub))
      return ()
    | .halted, .halted =>
      evalTactic (← `(tactic|
        first
        | (apply Config.IsRefinedBy.not_of_halted_bv;
           simp [simp_llvm, PoisonOr.IsRefinedBy, BitVec.msb,
             BitVec.saddOverflow, BitVec.uaddOverflow,
             BitVec.ssubOverflow, BitVec.usubOverflow,
             BitVec.smulOverflow, BitVec.umulOverflow];
           try decide)
        | (apply Config.IsRefinedBy.not_of_halted_float;
           simp [simp_llvm, PoisonOr.IsRefinedBy];
           try decide)))
      return ()
    | _, _ =>
      let steppedL ← stepConcreteLeft actL
      if steppedL then
        runConcreteRefutation n
      else
        let steppedR ← stepConcreteRight actL actR
        if steppedR then
          runConcreteRefutation n
        else
          return ()

/-- Extract `(srcExpr, tgtExpr)` from `⊢ ¬ (src ⊒ tgt)`. -/
def extractNotDefRefines : TacticM (Expr × Expr × Expr) := do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  if tgt.isAppOfArity ``Not 1 then
    let inner ← whnfR tgt.appArg!
    let dflt := mkConst ``RefinementEnv.default
    if inner.isAppOfArity ``HRefinement.IsRefinedBy 5 then
      return (dflt, inner.getArg! 3, inner.getArg! 4)
    if inner.isAppOfArity ``Definition.IsRefinedBy 2 then
      return (dflt, inner.getArg! 0, inner.getArg! 1)
    if inner.isAppOfArity ``Definition.IsRefinedByIn 3 then
      return (inner.getArg! 0, inner.getArg! 1, inner.getArg! 2)
  throwError "llvm_disprove: expected goal of the form `¬ (src ⊒ tgt)` (or `⊒[cfg]`, `⊒⟨env⟩`), got:{indentExpr tgt}"

/-- Run `c` with the executable interpreter (default oracle) to a final configuration, at most
`fuel` steps; also return the steps taken. Tail-recursive (see `Disprove.Search.runToFinal`). -/
private def runCounting (fuel used : Nat) (o : OracleState) (c : Semantics.Config) :
    Semantics.Config × Nat :=
  match fuel with
  | 0 => (c, used)
  | n + 1 =>
    match c with
    | .running _ =>
      let (_, c1, o1) := execStep o c
      runCounting n (used + 1) o1 c1
    | _ => (c, used)

/-- The events a run emits (whether the trace is empty decides whether its termination counts). -/
private def runEvents (fuel : Nat) (c : Semantics.Config) : List TraceEvent :=
  (runSteps fuel default c).1

private unsafe def evalArgsImpl (e : Expr) : MetaM (List RegisterValue) :=
  Lean.Meta.evalExpr (List RegisterValue) (mkApp (mkConst ``List [levelZero]) (mkConst ``RegisterValue)) e

@[implemented_by evalArgsImpl]
private def evalArgs (_ : Expr) : MetaM (List RegisterValue) :=
  throwError "evalArgs requires compiled VM"

private unsafe def evalDefnImpl (e : Expr) : MetaM AST.Definition :=
  Lean.Meta.evalExpr AST.Definition (mkConst ``AST.Definition) e

@[implemented_by evalDefnImpl]
private def evalDefn (_ : Expr) : MetaM AST.Definition :=
  throwError "evalDefn requires compiled VM"

private unsafe def evalEnvImpl (e : Expr) : MetaM RefinementEnv :=
  Lean.Meta.evalExpr RefinementEnv (mkConst ``RefinementEnv) e

@[implemented_by evalEnvImpl]
def evalEnv (_ : Expr) : MetaM RefinementEnv :=
  throwError "evalEnv requires compiled VM"

/-- The witness's context besides the arguments: the external environment and the initial memory,
with an expression proving the memory well-formed. -/
structure WitnessCtx where
  ext : ExtEnv := {}
  mem : MemoryState := {}
  memWf : Expr := mkConst ``MemoryState.empty_wf
  /-- Values to try for the target's choices first (e.g. the target's values in the
  counterexample a witness comes from). -/
  hints : List Nat := []

/-- How the target side of a refutation goal `¬ Config.IsRefinedBy ids cX cY` was certified. -/
private inductive TargetCert
  /-- `cY` was replaced by the behaviour of an interpreter run: `.ub _` or `.halted vY mY`. -/
  | replaced
  /-- The run emits events, so `cY` is kept: `hT : Terminates cY trY vY mY`, with `tr` the events
  (for choosing what tells the sides apart). -/
  | evented (hT cY trY vY mY : Expr) (tr : List TraceEvent)
  /-- The run aborts after emitting events, so `cY` is kept (`hY : CanAbort cY`): refuted only by
  a source that cannot abort at all (an abort of the source after a prefix of the events would be
  refined by it). -/
  | abortsEvented (hY cY hAb trY : Expr) (tr : List TraceEvent)
  | failed

private def TargetCert.ok : TargetCert → Bool
  | .failed => false
  | _ => true

/-! ### Candidate oracles for the target's choices

Any run of the target is one of its behaviours (`runSteps_sound`), so the oracle of the run to
certify is only a heuristic choice: the first candidate whose run tells the sides apart is used,
and its run is checked by the kernel like any other. The sources of candidates, in order: -/

/-- A named source of candidate oracles. -/
private structure OracleSource where
  name : String
  oracles : List (OracleState × Expr)

/-- Every draw is `c` (an `undef` of any width is then `c`, truncated). -/
private def constOracles (cs : List Nat) : List (OracleState × Expr) :=
  cs.eraseDups.map fun c => (constOracle c, mkApp (mkConst ``constOracle) (mkNatLit c))

/-- Integer edges and special floats (bit patterns), see `targetOracleSources`. -/
private def specialValues : List Nat :=
  ([8, 16, 32, 64].flatMap fun w => [2 ^ (w - 1), 2 ^ (w - 1) - 1, 2 ^ w - 1]) ++
  ([(5, 10), (8, 23), (11, 52)].flatMap fun (e, m) =>
    let sign := 2 ^ (e + m)
    let inf := (2 ^ e - 1) * 2 ^ m
    [sign, inf, sign + inf, inf + 2 ^ (m - 1), inf - 1, 1])

private def targetOracleSources (hints : List Nat) (src tgt : AST.Definition) : List OracleSource := [
  -- 1. the interpreter's default (every draw 0)
  { name := "default", oracles := [(searchOracle 0, mkApp (mkConst ``searchOracle) (mkNatLit 0))] },
  -- 2. the witness's hints: values the counterexample reports for the target
  { name := "hints", oracles := constOracles (hints.map (· % 2 ^ 64)) },
  -- 3. constants of the programs and their neighbours
  { name := "constants", oracles := constOracles
      (((collectDefInts tgt ++ collectDefInts src).flatMap fun n =>
        [n, n + 1, n - 1, -n]).map (fun n => (n % 2 ^ 64).toNat)) },
  -- 4. special values: the edges of integers (minimum, maximum, all ones) of the usual widths and
  -- the special floats (signed zeros and infinities, a quiet NaN, the largest finite and the
  -- smallest subnormal) of half, float and double
  { name := "special values", oracles := constOracles specialValues },
  -- 5. pseudo-random streams (`searchOracle`)
  { name := "streams", oracles := ((List.range searchOracleCount).drop 1).map fun i =>
      (searchOracle i, mkApp (mkConst ``searchOracle) (mkNatLit i)) }
]

/-- Certify the target side of `⊢ ¬ Config.IsRefinedBy ids cX (initCallConfig … tgt args)` by
running it with the executable interpreter, checked in the kernel (`runSteps_sound`). The run's
oracle is the first candidate whose run tells the sides apart. If the run aborts, or halts without
events, the target configuration is replaced by that outcome (`.replaced`). If it halts after
emitting events, the goal is kept and the run's termination is returned (`.evented`). This handles
any instruction on the target side; `.failed` (goal unchanged) if the run does not stop. -/
private def replaceTargetByExecution (env : RefinementEnv) (w : WitnessCtx) (srcExpr tgtExpr argsExpr : Expr)
    (oracle? : Option (OracleState × Expr) := none) : TacticM TargetCert :=
  withTheReader Core.Context (fun ctx =>
    -- certification is not bounded by the search's heartbeat budget (the run is fixed by now)
    { ctx with maxRecDepth := max ctx.maxRecDepth 100000, maxHeartbeats := 0 }) do
  let dbg (m : MessageData) : TacticM Unit := do
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m
  let tgt ← evalDefn tgtExpr
  let src ← evalDefn srcExpr
  let args ← evalArgs argsExpr
  let cfg := env.cfg
  let c0 := initCallConfig cfg env.dl w.mem env.fns env.decls tgt args w.ext
  -- the source's outcome (interpreter, default oracle): the target behaviour to certify is one it
  -- cannot match
  let srcC0 := initCallConfig cfg env.dl w.mem env.fns env.decls src args w.ext
  let (srcFinal, srcUsed) := runCounting cfg.maxSteps 0 default srcC0
  let srcTr := runEvents (srcUsed + 1) srcC0
  -- the target run tells the sides apart: it aborts, or halts with a value or events the source's
  -- cannot refine to
  let distinguishes (cf : Semantics.Config) (tr : List TraceEvent) : Bool :=
    match srcFinal, cf with
    -- a source that aborts after events: told apart by a target run whose events do not start
    -- with a refinement of them (an abort before any event is refined by every target)
    | .ub _, .halted _ _ | .ub _, .ub _ | .ub _, .resourceError _ =>
      !srcTr.isEmpty && tracePrefixNotB srcTr tr
    | .ub _, _ => false
    | _, .ub _ | _, .resourceError _ => true
    | .halted vX _, .halted vY _ => notRefinesB vX vY || traceNotRefinesB srcTr tr
    -- a source that stops with a static error has no behaviour a halting target refines
    | .staticError _, .halted _ _ => true
    | _, _ => false
  -- the candidate oracles for the target's choices (`targetOracleSources`), in order
  let oracles := (targetOracleSources w.hints src tgt).flatMap (·.oracles)
  let runWith (o : OracleState) : Semantics.Config × Nat × List TraceEvent :=
    let (cf, used) := runCounting cfg.maxSteps 0 o c0
    (cf, used, (runSteps (used + 1) o c0).1)
  let first := oracles.head!
  let pick : Expr × Semantics.Config × Nat × List TraceEvent := match oracle? with
    | some (o, oE) => (oE, runWith o)
    | none => (oracles.findSome? fun (o, oE) =>
        let r := runWith o
        if distinguishes r.1 r.2.2 then some (oE, r) else none).getD (first.2, runWith first.1)
  let (oE, cf, used, tgtTr) := pick
  -- a given oracle is not checked against the source's default run (a source with choices has
  -- other runs, `Config.Avoids`)
  if oracle?.isNone && !distinguishes cf tgtTr then
    let kind : Semantics.Config → String
      | .halted v _ => s!"halted {(quoteRegisterValue v).dbgToString.take 80}"
      | .ub m => s!"ub {m.take 60}" | .staticError m => s!"static {m.take 60}"
      | .running _ => "running" | .resourceError _ => "resource"
    dbg m!"DTSTUCK target-no-distinguishing-run src={kind srcFinal} tgt={kind cf} srcEv={srcTr.length} tgtEv={tgtTr.length}"
    return .failed
  let oi := oE
  let some (_, cY) ← getNotRefinedConfigs | do dbg m!"DTSTUCK target-no-goal"; return .failed
  -- the initial memory is well-formed (for `runSteps_sound`)
  let wfStx ← Term.exprToSyntax w.memWf
  let fuelE := mkNatLit (used + 1)
  let auxEq (lhs rhs ty : Expr) : MetaM Expr :=
    kernelTheorem (mkApp3 (mkConst ``Eq [1]) ty lhs rhs) (mkApp2 (mkConst ``Eq.refl [1]) ty rhs)
  let runCfgE := mkApp3 (mkConst ``runCfgO) oE fuelE cY
  let s ← saveState
  try
    if cf.isAbortB then
      let h ← auxEq (mkApp (mkConst ``Semantics.Config.isAbortB) runCfgE) (mkConst ``Bool.true) (mkConst ``Bool)
      let hStx ← Term.exprToSyntax h
      let fStx := Syntax.mkNumLit (toString (used + 1))
      let oStx ← Term.exprToSyntax oE
      if tgtTr.isEmpty then
        -- a silent abort: the target is replaced by `.ub ""`
        let htr ← auxEq (mkApp3 (mkConst ``runTraceO) oE fuelE cY)
          (mkApp (mkConst ``List.nil [0]) (mkConst ``TraceEvent))
          (mkApp (mkConst ``List [0]) (mkConst ``TraceEvent))
        let htrStx ← Term.exprToSyntax htr
        evalTactic (← `(tactic|
          refine Config.IsRefinedBy.not_of_canAbort_right
            (AbortsAfter.of_runCfgO_nil $oStx $fStx (initCallConfig_wf $wfStx _ _ _ _ _ _ _) $htrStx $hStx) ?_))
        return .replaced
      -- an abort after events: kept, for a source that cannot abort
      let hY ← (← getMainGoal).withContext do
        let e ← Term.elabTermAndSynthesize (← `(CanAbort.of_runCfgO $oStx $fStx
          (initCallConfig_wf $wfStx _ _ _ _ _ _ _) $hStx)) none
        instantiateMVars e
      dbg m!"DTSTEP tgt-aborts-after-events ({tgtTr.length} events)"
      let hAb ← (← getMainGoal).withContext do
        let e ← Term.elabTermAndSynthesize (← `(AbortsAfter.of_runCfgO $oStx $fStx
          (initCallConfig_wf $wfStx _ _ _ _ _ _ _) $hStx)) none
        instantiateMVars e
      return .abortsEvented hY cY hAb (mkApp3 (mkConst ``runTraceO) oE fuelE cY) tgtTr
    match cf with
    | .halted _ _ =>
      if !tgtTr.isEmpty then
        -- keep `cY`: `Terminates cY (runTraceO o fuel cY) vY mY` by the interpreter run
        let h ← auxEq (mkApp (mkConst ``Semantics.Config.isHaltedB) runCfgE) (mkConst ``Bool.true) (mkConst ``Bool)
        let hStx ← Term.exprToSyntax h
        let fStx := Syntax.mkNumLit (toString (used + 1))
        let oStx ← Term.exprToSyntax oE
        let hT ← (← getMainGoal).withContext do
          let e ← Term.elabTermAndSynthesize (← `(Terminates.of_runCfgO_halted $oStx $fStx
            (initCallConfig_wf $wfStx _ _ _ _ _ _ _) $hStx)) none
          instantiateMVars e
        dbg m!"DTSTEP tgt-evented (oracle {oi}, {tgtTr.length} events)"
        return .evented hT cY (mkApp3 (mkConst ``runTraceO) oE fuelE cY)
          (mkApp (mkConst ``Semantics.Config.haltedVal!) runCfgE)
          (mkApp (mkConst ``Semantics.Config.haltedMem!) runCfgE) tgtTr
      -- the value, named by its projection (any type: no quoting)
      let vE := mkApp (mkConst ``Semantics.Config.haltedVal!) runCfgE
      let listTy := mkApp (mkConst ``List [0]) (mkConst ``TraceEvent)
      let htr ← auxEq (mkApp3 (mkConst ``runTraceO) oE fuelE cY)
        (mkApp (mkConst ``List.nil [0]) (mkConst ``TraceEvent)) listTy
      let optTy := mkApp (mkConst ``Option [0]) (mkConst ``RegisterValue)
      let hv ← auxEq (mkApp (mkConst ``Semantics.Config.haltedVal?) runCfgE)
        (mkApp2 (mkConst ``Option.some [0]) (mkConst ``RegisterValue) vE) optTy
      let htrStx ← Term.exprToSyntax htr
      dbg m!"DTSTEP tgt-aux-done (oracle {oi})"
      let hvStx ← Term.exprToSyntax hv
      let fStx := Syntax.mkNumLit (toString (used + 1))
      let oStx ← Term.exprToSyntax oE
      evalTactic (← `(tactic|
        refine Config.IsRefinedBy.not_of_terminates_right
          (Terminates.of_runCfgO $oStx $fStx (initCallConfig_wf $wfStx _ _ _ _ _ _ _) $htrStx $hvStx) ?_))
      evalTactic (← `(tactic| intro _))
      dbg m!"DTSTEP tgt-refined"
      return .replaced
    | _ =>
      let k := match cf with
        | .running _ => "running" | .staticError m => s!"staticError {m}" | _ => "other"
      dbg m!"DTSTUCK target-run-ends {k} after {used} steps"
      return .failed
  catch e =>
    restoreState s
    dbg m!"DTSTUCK target-cert-error {e.toMessageData}"
    return .failed

/-- Whether a run (under the default oracle) reaches a step taking a choice the interpreter's
oracle does not cover (`Config.nextChoiceFree`): a source whose behaviours are not one run. -/
private def takesChoice (c0 : Semantics.Config) (fuel : Nat) : Bool := Id.run do
  let mut c := c0
  for _ in [:fuel] do
    match c with
    | .running _ =>
      if !c.nextChoiceFree then return true
      c := (execStep default c).2.1
    | _ => return false
  return false

/-- Run the source with the interpreter: `.ok (n, final)` if each of its first `n` steps is
choice-free and silent and it then stops (`final` halted or stuck), else why not. -/
private def runSourceDet (c0 : Semantics.Config) (fuel : Nat) : Except String (Nat × Semantics.Config) := Id.run do
  let mut c := c0
  let mut n := 0
  for _ in [:fuel] do
    match c with
    | .running _ =>
      if !c.nextChoiceFree then return .error s!"step {n} takes a choice"
      let (ev, c1, o1) := execStep default c
      if o1.index != 0 then return .error s!"step {n} draws from the oracle"
      if ev.isSome then return .error s!"step {n} emits an event"
      c := c1; n := n + 1
    | _ => break
  match c with
  | .halted _ _ | .staticError _ => return .ok (n, c)
  | .ub _ => return .error s!"the source run aborts after {n} steps"
  | _ => return .error s!"the source run does not stop within {fuel} steps"

/-- Certify the source side by execution (`DetRun`, `Config.IsRefinedBy.not_of_detRun_left`) and
close the goal `¬ Config.IsRefinedBy ids cX cY`, where `cY` is `.ub _` or `.halted vY m` (after
`replaceTargetByExecution`). The run is checked in the kernel, with the oracle a free variable for
the independence of each step, so every instruction is supported. Returns `false` (goal unchanged)
if the source run takes a choice, emits an event, or does not stop. -/
private def certifySourceByExecution (env : RefinementEnv) (w : WitnessCtx) (srcExpr argsExpr : Expr) : TacticM Bool :=
  withTheReader Core.Context (fun ctx =>
    -- certification is not bounded by the search's heartbeat budget (the run is fixed by now)
    { ctx with maxRecDepth := max ctx.maxRecDepth 100000, maxHeartbeats := 0 }) do
  let some (_, cY) ← getNotRefinedConfigs | do
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK source-no-goal"
      return false
  let src ← evalDefn srcExpr
  let args ← evalArgs argsExpr
  let cfg := env.cfg
  let c0 := initCallConfig cfg env.dl w.mem env.fns env.decls src args w.ext
  let (n, final) ← match runSourceDet c0 cfg.maxSteps with
    | .ok r => pure r
    | .error why =>
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK source-run {why}"
      return false
  let s ← saveState
  try
    -- the certificate, in chunks of `chunk` steps (`DetRun k c` for each), built right to left
    let oracleTy := mkConst ``OracleState
    let dflt ← mkAppOptM ``Inhabited.default #[some oracleTy, none]
    let reflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let evTy := mkApp (mkConst ``Option [0]) (mkConst ``TraceEvent)
    let cfgTy := mkConst ``Semantics.Config
    let reflNone := mkApp2 (mkConst ``Eq.refl [1]) evTy (mkApp (mkConst ``Option.none [0]) (mkConst ``TraceEvent))
    let chunk := 100000
    let mut left := n
    while left > 0 do
      let m := min chunk left
      let some (cX, _) ← getNotRefinedConfigs | throwError "lost the refutation goal"
      let mut cs : Array Expr := #[cX]
      for _ in [:m] do
        cs := cs.push (mkApp (mkConst ``succCfg) cs.back!)
      let mut proof := mkConst ``True.intro
      for k' in [:m] do
        let k := m - 1 - k'
        let ck := cs[k]!
        let x := mkApp2 (mkConst ``stepEvOf) dflt ck
        let y := mkApp2 (mkConst ``stepCfgErased) dflt ck
        let indep ← withLocalDeclD `o oracleTy fun o => do
          let a := mkApp3 (mkConst ``Eq [1]) evTy (mkApp2 (mkConst ``stepEvOf) o ck) x
          let b := mkApp3 (mkConst ``Eq [1]) cfgTy (mkApp2 (mkConst ``stepCfgErased) o ck) y
          mkLambdaFVars #[o] (mkApp4 (mkConst ``And.intro) a b
            (mkApp2 (mkConst ``Eq.refl [1]) evTy x) (mkApp2 (mkConst ``Eq.refl [1]) cfgTy y))
        proof := mkAppN (mkConst ``DetRun.cons)
          #[mkNatLit k', ck, reflTrue, reflTrue, reflNone, indep, proof]
      let cert ← kernelTheorem (mkApp2 (mkConst ``DetRun) (mkNatLit m) cX) proof
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP src-cert-done"
      let certStx ← Term.exprToSyntax cert
      evalTactic (← `(tactic| refine Config.IsRefinedBy.not_of_detRun_left _ $certStx ?_))
      left := left - m
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP src-chunk-applied"
    -- compare the final configurations
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP src-compare"
    let some (finalE, _) ← getNotRefinedConfigs | throwError "lost the refutation goal"
    let cYw ← whnfR cY
    let auxEq (lhs rhs ty : Expr) (lvl : Level) : MetaM Expr :=
      kernelTheorem (mkApp3 (mkConst ``Eq [lvl]) ty lhs rhs) (mkApp2 (mkConst ``Eq.refl [lvl]) ty rhs)
    match final with
    | .halted vX _ =>
      if cYw.isAppOf ``Semantics.Config.ub then
        let h ← auxEq (mkApp (mkConst ``Option.isSome [0]) (mkConst ``RegisterValue) |>.app
          (mkApp (mkConst ``Semantics.Config.haltedVal?) finalE)) (mkConst ``Bool.true) (mkConst ``Bool) 1
        let hStx ← Term.exprToSyntax h
        evalTactic (← `(tactic| exact Config.IsRefinedBy.not_of_haltedB_ub $hStx))
      else
        let _ := vX
        let vXE := mkApp (mkConst ``Semantics.Config.haltedVal!) finalE
        let optTy := mkApp (mkConst ``Option [0]) (mkConst ``RegisterValue)
        let h ← auxEq (mkApp (mkConst ``Semantics.Config.haltedVal?) finalE)
          (mkApp2 (mkConst ``Option.some [0]) (mkConst ``RegisterValue) vXE) optTy 1
        let hStx ← Term.exprToSyntax h
        -- the values are unrelated: decided by evaluation (`notRefinesB`)
        let vYE := cYw.getArg! 0
        let hb ← auxEq (mkApp2 (mkConst ``notRefinesB) vXE vYE) (mkConst ``Bool.true) (mkConst ``Bool) 1
        let hne := mkApp3 (mkConst ``not_isRefinedBy_of_notRefinesB) vXE vYE hb
        let hneStx ← Term.exprToSyntax hne
        evalTactic (← `(tactic| exact Config.IsRefinedBy.not_of_haltedVal_halted $hStx $hneStx))
    | .staticError _ =>
      let h ← auxEq (mkApp (mkConst ``Semantics.Config.isStaticB) finalE) (mkConst ``Bool.true) (mkConst ``Bool) 1
      let hStx ← Term.exprToSyntax h
      if cYw.isAppOf ``Semantics.Config.ub then
        evalTactic (← `(tactic| exact Config.IsRefinedBy.not_of_static_ub $hStx))
      else
        evalTactic (← `(tactic| exact Config.IsRefinedBy.not_of_static_halted $hStx))
    | _ => throwError "unexpected final source configuration"
    if !(← getGoals).isEmpty then if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK source-goals-left {← getMainTarget}"
    return (← getGoals).isEmpty
  catch e =>
    restoreState s
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
      dbgLog m!"DTSTUCK source-cert-error {e.toMessageData}"
    return false

/-! ### Relocation rules

How each step of an allocating source is certified (`Disprove/Reloc.lean`). The rules are tried in
order; the first whose checker accepts the step certifies it. A rule is its checker (a `Bool`
function of `k0` and the step's configuration, evaluated here and again by the kernel), its lemma,
and the premises the lemma takes after `k0` and the configuration. Every premise is a kernel
computation on the concrete configuration, so a certificate is the lemmas applied to `Eq.refl`
proofs. To support a new instruction, add a lemma with this shape and a row here. -/

/-- A premise of a relocation lemma, after its arguments `k0` and `c`. -/
private inductive RelocPremise
  /-- `c.isRunningB = true` / the rule's checker `= true` (both decided by evaluation). -/
  | evalTrue
  /-- `F c = G c` for the named `G : Config → _` (the lemma states `F`). -/
  | eqFn (g : Name)
  /-- `∀ o β n, F k0 β n o c = G k0 β n o c` for the named `G`. -/
  | eqRel (g : Name)
  /-- `∀ o β n, (K o β n).1 = none ∧ (K o β n).2.1.erase = (relocCfg k0 β n (succCfg c)).erase`,
  with `K` the named `k0 β n o c ↦ _` or, for `none`, the relocated interpreter step itself. -/
  | step (k? : Option Name)
  /-- `∀ β n, (relocCfg k0 β n c).nextChoiceFree = true`. -/
  | choiceFree
  /-- `∀ n, (c.withNextAddr n).nextChoiceFree = true`. -/
  | choiceFreeUnmoved
  /-- `∀ o n, (execStep o (c.withNextAddr n)).1 = none ∧ (execStep o (c.withNextAddr n)).2.1.erase = ((succCfg c).withNextAddr n).erase`. -/
  | stepUnmoved

private structure RelocRule where
  name : String
  /-- Does the rule apply to the step at this configuration? -/
  applies : AllocId → Semantics.Config → Bool
  /-- `lemma k0 c premises... : RelocStep k0 c (succCfg c)`. -/
  lemma : Name
  premises : List RelocPremise

private instance : Inhabited RelocRule :=
  ⟨{ name := "", applies := fun _ _ => false, lemma := .anonymous, premises := [] }⟩

/-- The relocation rules, most specific first. -/
private def relocRules : List RelocRule := [
  -- a new object, placed anywhere valid (`RelocStep.alloca`)
  { name := "alloca", applies := allocaCheck, lemma := ``RelocStep.alloca_of_check,
    premises := [.evalTrue] },
  { name := "alloca with a count", applies := allocaNCheck, lemma := ``RelocStep.allocaN_of_check,
    premises := [.evalTrue, .eqFn ``allocaCnt0E, .eqRel ``allocaCntRE] },
  -- memory accesses through a moved pointer (`verifyMemAccess_reloc_ok`)
  { name := "load", applies := loadCheck, lemma := ``RelocStep.load_of_check,
    premises := [.evalTrue, .step ``loadKR, .choiceFree, .evalTrue] },
  { name := "store", applies := storeCheck, lemma := ``RelocStep.store_of_check,
    premises := [.evalTrue, .eqFn ``cfgMem?, .eqRel ``storeValE, .choiceFree, .evalTrue] },
  -- address arithmetic on a moved pointer (`evalGEPValuesPure_reloc`)
  { name := "getelementptr", applies := gepCheck, lemma := ``RelocStep.gep_of_check,
    premises := [.evalTrue, .eqRel ``gepIdxE, .step ``gepKR, .choiceFree, .evalTrue] },
  -- pointer comparisons no placement changes (`icmpSafe`, `icmpCross`, `icmpFar`)
  { name := "icmp", applies := icmpCheck, lemma := ``RelocStep.icmp_of_check,
    premises := [.evalTrue, .eqRel ``icmpOpsE, .step ``icmpKR, .choiceFree, .evalTrue] },
  -- choice-free step with no relocatable objects in either state (`RelocStep.of_exec_unmoved`)
  { name := "unmoved",
    applies := fun k0 c => c.nextChoiceFree && startCheck k0 c && startCheck k0 (succCfg c),
    lemma := ``RelocStep.of_exec_unmoved,
    premises := [.evalTrue, .evalTrue, .choiceFreeUnmoved, .stepUnmoved, .evalTrue] },
  -- any other choice-free step: the kernel evaluates it with the placement free (`RelocStep.of_exec`)
  { name := "plain", applies := fun _ c => c.nextChoiceFree, lemma := ``RelocStep.of_exec,
    premises := [.evalTrue, .choiceFree, .step none, .evalTrue] }
]

/-- A short description of the next instruction of a configuration (for diagnostics). -/
private def nextInstrDesc (c : Semantics.Config) : String :=
  match c with
  | .running st =>
    match st.frames with
    | f :: _ =>
      match f.remainingCode with
      | (_, i) :: _ => ((toString (repr i)).take 160).toString
      | [] => ((toString (repr f.terminator.2)).take 160).toString
    | [] => "empty stack"
  | _ => "stopped"

/-- How one step of the source run is certified: by a relocation rule (a silent step), or, for a
step that emits an event (a call of an external function), by kernel evaluation with the placement
free, which also fixes the event (`RelocStepE.of_exec`: the step is choice-free and its event does
not depend on the placement). -/
private inductive RelocKind
  | rule (r : RelocRule)
  | event

private instance : Inhabited RelocKind := ⟨.event⟩

private def RelocKind.name : RelocKind → String
  | .rule r => r.name
  | .event => "event"

/-- Classify the steps of the source run for a relocation certificate (`RelocRun`/`RelocRunE`):
returns the kinds, the final configuration and the events, or why the run cannot be certified this
way. -/
private def classifyRelocRun (k0 : AllocId) (c0 : Semantics.Config) (fuel : Nat) :
    Except String (Array RelocKind × Semantics.Config × List TraceEvent) := Id.run do
  let mut c := c0
  let mut kinds : Array RelocKind := #[]
  let mut tr : Array TraceEvent := #[]
  for _ in [:fuel] do
    match c with
    | .running _ =>
      let (ev, c1, o1) := execStep default c
      if o1.index != 0 then
        return .error s!"step {kinds.size} draws from the oracle: {nextInstrDesc c}"
      match ev with
      | some e =>
        if !c.nextChoiceFree then
          return .error s!"step {kinds.size} emits an event and takes a choice: {nextInstrDesc c}"
        kinds := kinds.push .event; tr := tr.push e
      | none =>
        match relocRules.find? (·.applies k0 c) with
        | some r => kinds := kinds.push (.rule r)
        | none => return .error s!"step {kinds.size} takes a choice relocation does not cover: {nextInstrDesc c}"
      c := c1
    | _ => break
  match c with
  | .halted _ _ | .ub _ => return .ok (kinds, c, tr.toList)
  | _ => return .error s!"the source run does not halt within {fuel} steps"

/-- Certify a source that allocates, for every placement of its objects (`RelocRun`,
`Config.IsRefinedBy.not_of_relocRun_halted`/`_ub`), and close the goal
`¬ Config.IsRefinedBy ids cX cY` with `cY` the target's `.ub _` or `.halted vY m`. Every step is
kernel-checked with the placement `β`, the bump pointer `n` and the oracle free variables. Returns
`false` (goal unchanged) when a step is not covered (it observes a moved address, ...). -/
private def certifySourceByRelocation (env : RefinementEnv) (w : WitnessCtx) (srcExpr argsExpr : Expr)
    (tgt : TargetCert := .replaced) : TacticM Bool :=
  withTheReader Core.Context (fun ctx =>
    -- certification is not bounded by the search's heartbeat budget (the run is fixed by now)
    { ctx with maxRecDepth := max ctx.maxRecDepth 100000, maxHeartbeats := 0 }) do
  let dbg (m : MessageData) : TacticM Unit := do
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m
  let some (cX, cY) ← getNotRefinedConfigs | do dbg m!"DTSTUCK reloc-no-goal"; return false
  let src ← evalDefn srcExpr
  let args ← evalArgs argsExpr
  let cfg := env.cfg
  let c0 := initCallConfig cfg env.dl w.mem env.fns env.decls src args w.ext
  let k0 := c0.nextAllocId!
  let startDisj := match c0 with | .running st => objsDisjB st.memory.objects | _ => true
  if !(c0.noObjsFromB k0 && startCheck k0 c0 && startDisj) then
    dbg m!"DTSTUCK reloc-initial-objects"; return false
  let (kinds, final, srcTr) ← match classifyRelocRun k0 c0 cfg.maxSteps with
    | .ok r => pure r
    | .error why =>
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK reloc-run {why}"
      return false
  -- the source halts, or aborts after events (an abort before any is refined by every target)
  let srcAborts := final matches .ub _
  if !(final.isHaltedB || (srcAborts && !srcTr.isEmpty)) then
    dbg m!"DTSTUCK reloc-final-not-halted"; return false
  -- with events on either side, the certificate carries the source's events (`RelocRunE`)
  let events := !srcTr.isEmpty || match tgt with | .evented .. | .abortsEvented .. => true | _ => false
  let s ← saveState
  try
    let natTy := mkConst ``Nat
    let oracleTy := mkConst ``OracleState
    let betaTy ← mkArrow (mkConst ``AllocId) natTy
    let dflt ← mkAppOptM ``Inhabited.default #[some oracleTy, none]
    let reflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let evTy := mkApp (mkConst ``Option [0]) (mkConst ``TraceEvent)
    let cfgTy := mkConst ``Semantics.Config
    let noneEv := mkApp (mkConst ``Option.none [0]) (mkConst ``TraceEvent)
    let reflNone := mkApp2 (mkConst ``Eq.refl [1]) evTy noneEv
    let k0E := mkNatLit k0
    let m := kinds.size
    let mut cs : Array Expr := #[cX]
    for _ in [:m] do
      cs := cs.push (mkApp (mkConst ``succCfg) cs.back!)
    -- `fun β n => (relocCfg k0 β n c).nextChoiceFree = true` by evaluation
    let hcfOf (_ck : Expr) : MetaM Expr :=
      withLocalDeclD `β betaTy fun β => withLocalDeclD `n natTy fun n =>
        mkLambdaFVars #[β, n] reflTrue
    -- `fun o β n => ⟨rfl, rfl⟩` for `(F o β n).1 = none ∧ (F o β n).2.1.erase = (relocCfg k0 β n (succCfg c)).erase`
    let stepEqOf (ck : Expr) (F : Expr → Expr → Expr → Expr) (evF : Expr → Expr := fun _ => noneEv) :
        MetaM Expr :=
      withLocalDeclD `o oracleTy fun o => withLocalDeclD `β betaTy fun β =>
        withLocalDeclD `n natTy fun n => do
          let r := F o β n
          let evE := evF β
          let lhs1 := mkApp3 (mkConst ``Prod.fst [0, 0]) evTy
            (← mkAppM ``Prod #[cfgTy, oracleTy]) r
          let lhs2 := mkApp (mkConst ``Semantics.Config.erase)
            (mkApp3 (mkConst ``Prod.fst [0, 0]) cfgTy oracleTy
              (mkApp3 (mkConst ``Prod.snd [0, 0]) evTy (← mkAppM ``Prod #[cfgTy, oracleTy]) r))
          let rhs2 := mkApp (mkConst ``Semantics.Config.erase)
            (mkApp4 (mkConst ``relocCfg) k0E β n (mkApp (mkConst ``succCfg) ck))
          let a := mkApp3 (mkConst ``Eq [1]) evTy lhs1 evE
          let b := mkApp3 (mkConst ``Eq [1]) cfgTy lhs2 rhs2
          mkLambdaFVars #[o, β, n] (mkApp4 (mkConst ``And.intro) a b (mkApp2 (mkConst ``Eq.refl [1]) evTy evE)
            (mkApp2 (mkConst ``Eq.refl [1]) cfgTy rhs2))
    -- the proof of one premise of a rule's lemma
    let premiseArg (k0E ck : Expr) : RelocPremise → MetaM Expr
      | .evalTrue => pure reflTrue
      | .eqFn g => mkEqRefl (mkApp (mkConst g) ck)
      | .eqRel g => do
        withLocalDeclD `o oracleTy fun o => withLocalDeclD `β betaTy fun β =>
          withLocalDeclD `n natTy fun n => do
            mkLambdaFVars #[o, β, n] (← mkEqRefl (mkAppN (mkConst g) #[k0E, β, n, o, ck]))
      | .step (some kn) => stepEqOf ck fun o β n => mkAppN (mkConst kn) #[k0E, β, n, o, ck]
      | .step none => stepEqOf ck fun o β n =>
          mkApp2 (mkConst ``execStep) o (mkApp4 (mkConst ``relocCfg) k0E β n ck)
      | .choiceFree => hcfOf ck
      | .choiceFreeUnmoved =>
        withLocalDeclD `n natTy fun n => mkLambdaFVars #[n] reflTrue
      | .stepUnmoved =>
        withLocalDeclD `o oracleTy fun o => withLocalDeclD `n natTy fun n => do
          let r := mkApp2 (mkConst ``execStep) o
            (mkApp2 (mkConst ``Semantics.Config.withNextAddr) n ck)
          let lhs1 := mkApp3 (mkConst ``Prod.fst [0, 0]) evTy
            (← mkAppM ``Prod #[cfgTy, oracleTy]) r
          let lhs2 := mkApp (mkConst ``Semantics.Config.erase)
            (mkApp3 (mkConst ``Prod.fst [0, 0]) cfgTy oracleTy
              (mkApp3 (mkConst ``Prod.snd [0, 0]) evTy (← mkAppM ``Prod #[cfgTy, oracleTy]) r))
          let rhs2 := mkApp (mkConst ``Semantics.Config.erase)
            (mkApp2 (mkConst ``Semantics.Config.withNextAddr) n (mkApp (mkConst ``succCfg) ck))
          let a := mkApp3 (mkConst ``Eq [1]) evTy lhs1 noneEv
          let b := mkApp3 (mkConst ``Eq [1]) cfgTy lhs2 rhs2
          mkLambdaFVars #[o, n] (mkApp4 (mkConst ``And.intro) a b reflNone
            (mkApp2 (mkConst ``Eq.refl [1]) cfgTy rhs2))
    let mut proof := mkConst ``True.intro
    let mut steps : Array (Nat × Expr) := #[]
    for k' in [:m] do
      let k := m - 1 - k'
      let ck := cs[k]!
      let step ← match kinds[k]! with
        | .rule rule => do
          let mut args : Array Expr := #[k0E, ck]
          for pr in rule.premises do
            let arg ← premiseArg k0E ck pr
            args := args.push arg
          let st := mkAppN (mkConst rule.lemma) args
          -- a silent step of a run with events
          pure (if events then mkAppN (mkConst ``RelocStepE.of_none) #[k0E, ck, st, reflNone] else st)
        | .event => do
          -- the event, relocated with the configuration (pointers into moved objects move)
          let evF := fun β => mkApp4 (mkConst ``Option.map [0, 0]) (mkConst ``TraceEvent)
            (mkConst ``TraceEvent) (mkApp3 (mkConst ``relocEv) (mkApp (mkConst ``cfgObjs) ck) k0E β)
            (mkApp2 (mkConst ``stepEvOf) dflt ck)
          let hex ← stepEqOf ck (fun o β n => mkApp2 (mkConst ``execStep) o
            (mkApp4 (mkConst ``relocCfg) k0E β n ck)) evF
          pure (mkAppN (mkConst ``RelocStepE.of_exec) #[k0E, ck, reflTrue, ← hcfOf ck, hex, reflTrue])
      proof := mkAppN (mkConst (if events then ``RelocRunE.cons else ``RelocRun.cons))
        #[k0E, mkNatLit k', ck, reflTrue, step, proof]
      steps := steps.push (k, step)
    let certTy := mkApp3 (mkConst (if events then ``RelocRunE else ``RelocRun)) k0E (mkNatLit m) cX
    -- per-step kernel check times (`LNL_RELOC_PROFILE`)
    if (← IO.getEnv "LNL_RELOC_PROFILE").isSome then
      let mut c := c0
      let mut descs : Array String := #[]
      for _ in [:m] do
        descs := descs.push (nextInstrDesc c)
        c := (execStep default c).2.1
      for (k, step) in steps.reverse do
        let ck := cs[k]!
        let ty := if events then
            mkApp4 (mkConst ``RelocStepE) k0E ck (mkApp (mkConst ``succCfg) ck)
              (mkApp2 (mkConst ``stepEvOf) dflt ck)
          else mkApp3 (mkConst ``RelocStep) k0E ck (mkApp (mkConst ``succCfg) ck)
        let t0 ← IO.monoMsNow
        try discard <| kernelTheorem ty step catch _ => pure ()
        let t1 ← IO.monoMsNow
        dbgLog m!"DTPROF reloc-step {k} {(kinds[k]!).name} {descs[k]!} {t1 - t0}ms"
    let cert ← try kernelTheorem certTy proof
      catch e => do
        if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
          -- find the first step whose certificate the kernel rejects
          let mut c := c0
          let mut descs : Array String := #[]
          for _ in [:m] do
            descs := descs.push (nextInstrDesc c)
            c := (execStep default c).2.1
          for (k, step) in steps.reverse do
            let ck := cs[k]!
            let ty := if events then
                mkApp4 (mkConst ``RelocStepE) k0E ck (mkApp (mkConst ``succCfg) ck)
                  (mkApp2 (mkConst ``stepEvOf) dflt ck)
              else mkApp3 (mkConst ``RelocStep) k0E ck (mkApp (mkConst ``succCfg) ck)
            try discard <| kernelTheorem ty step
            catch _ =>
              dbgLog m!"DTSTUCK reloc-step {k} {(kinds[k]!).name} {descs[k]!}"
              break
        throw e
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP reloc-cert-done {m}"
    -- the final configuration, the identity relocation of the start, and the final value
    let finE := mkApp2 (mkConst ``finalRun) (mkNatLit m) cX
    let vXE := mkApp (mkConst ``Semantics.Config.haltedVal!) finE
    let mXE := mkApp (mkConst ``Semantics.Config.haltedMem!) finE
    let msgXE := mkApp (mkConst ``Semantics.Config.ubMsg!) finE
    let haltE := if srcAborts then mkApp (mkConst ``Semantics.Config.ub) msgXE
      else mkApp2 (mkConst ``Semantics.Config.halted) vXE mXE
    let hfin ← kernelTheorem (mkApp3 (mkConst ``Eq [1]) cfgTy finE haltE) (mkApp2 (mkConst ``Eq.refl [1]) cfgTy haltE)
    dbg m!"DTSTEP reloc-hfin"
    let zeroβ ← withLocalDeclD `i (mkConst ``AllocId) fun i => mkLambdaFVars #[i] (mkNatLit 0)
    let n0E := mkApp (mkConst ``Semantics.Config.nextAddr!) cX
    let hid := mkAppN (mkConst ``relocCfg_self_of_check) #[k0E, zeroβ, cX, reflTrue]
    let hv := mkAppN (mkConst ``Semantics.Config.relocValid_of_noObjs) #[k0E, zeroβ, cX, reflTrue, reflTrue]
    dbg m!"DTSTEP reloc-hid"
    let cYw ← whnfR cY
    dbg m!"DTSTEP reloc-cY"
    -- the closing term, with every argument explicit and the goal's own terms: kernel-checked
    -- against the goal, so the elaborator never unfolds the configurations
    let goalTy ← instantiateMVars (← getMainTarget)
    let idsE := goalTy.appArg!.getArg! 0
    let rvTy := mkConst ``RegisterValue
    let boolTrue (lhs : Expr) : MetaM Expr :=
      kernelTheorem (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true))
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
    let hfixOf : MetaM Expr := do
      let hfix ← withLocalDeclD `β betaTy fun β => do
        mkLambdaFVars #[β] (mkApp2 (mkConst ``Eq.refl [1]) rvTy vXE)
      let hfixT ← withLocalDeclD `β betaTy fun β => do
        mkForallFVars #[β] (mkApp3 (mkConst ``Eq [1]) rvTy
          (mkAppN (mkConst ``relocV) #[mkApp (mkConst ``MemoryState.objects) mXE, k0E, β, vXE]) vXE)
      kernelTheorem hfixT hfix
    let closing ← if srcAborts then
        -- the source aborts after its events: the target's behaviour must not start with a
        -- refinement of them
        let (hY, cYe, trYE, trY) ← match tgt with
          | .evented hT cYe trY vY mY tr =>
            pure (mkAppN (mkConst ``tgtBehaviour_terminates) #[cYe, trY, vY, mY, hT], cYe, trY, tr)
          | .abortsEvented _ cYe hAb trY tr =>
            pure (mkAppN (mkConst ``tgtBehaviour_aborts) #[cYe, trY, hAb], cYe, trY, tr)
          | _ =>
            let nilE := mkApp (mkConst ``List.nil [0]) (mkConst ``TraceEvent)
            if cYw.isAppOf ``Semantics.Config.ub then
              pure (mkAppN (mkConst ``tgtBehaviour_aborts)
                #[cYw, nilE, mkApp (mkConst ``AbortsAfter.ub) (cYw.getArg! 0)], cYw, nilE, [])
            else
              pure (mkAppN (mkConst ``tgtBehaviour_terminates)
                #[cYw, nilE, cYw.getArg! 0, cYw.getArg! 1,
                  mkApp2 (mkConst ``Terminates.halted_self) (cYw.getArg! 0) (cYw.getArg! 1)], cYw, nilE, [])
        if !tracePrefixNotRelocB k0 srcTr trY then
          throwError "the target's events start with the source's"
        let trXE := mkApp2 (mkConst ``traceOf) (mkNatLit m) cX
        let hne ← boolTrue (mkApp3 (mkConst ``tracePrefixNotRelocB) k0E trXE trYE)
        pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_relocRunE_aborts)
          #[idsE, k0E, mkNatLit m, cX, cYe, msgXE, trYE, n0E, cert, hfin, hid, hv, hY, hne])
      else if events then
        -- the target's behaviour: an abort, or termination with events `trY` and value `vY`
        let abortY : Expr × Expr := match tgt with
          | .abortsEvented hY cYe .. => (cYe, hY)
          | _ => (cYw, mkApp (mkConst ``CanAbort.ub_self) (cYw.getArg! 0))
        let target? : Option (Expr × Expr × Expr × Expr × Expr × List TraceEvent) ← match tgt with
          | .evented hT cYe trY vY mY tr => pure (some (hT, cYe, trY, vY, mY, tr))
          | .abortsEvented .. => pure none
          | _ =>
            if cYw.isAppOf ``Semantics.Config.ub then pure none
            else
              let vY := cYw.getArg! 0
              let mY := cYw.getArg! 1
              pure (some (mkApp2 (mkConst ``Terminates.halted_self) vY mY, cYw,
                mkApp (mkConst ``List.nil [0]) (mkConst ``TraceEvent), vY, mY, []))
        match target? with
        | none =>
          pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_relocRunE_abort)
            #[idsE, k0E, mkNatLit m, cX, abortY.1, vXE, mXE, n0E, cert, hfin, hid, hv, abortY.2])
        | some (hT, cYe, trYE, vYE, mYE, trY) => do
          let hfixE ← hfixOf
          -- what tells the sides apart: the events if they differ, else the values
          let trXE := mkApp2 (mkConst ``traceOf) (mkNatLit m) cX
          let a := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
            (mkApp3 (mkConst ``traceNotRefinesRelocB) k0E trXE trYE) (mkConst ``Bool.true)
          let b := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
            (mkApp2 (mkConst ``notRefinesB) vXE vYE) (mkConst ``Bool.true)
          let hne ← if traceNotRefinesRelocB k0 srcTr trY then
              pure (mkApp3 (mkConst ``Or.inl) a b
                (← boolTrue (mkApp3 (mkConst ``traceNotRefinesRelocB) k0E trXE trYE)))
            else
              pure (mkApp3 (mkConst ``Or.inr) a b (← boolTrue (mkApp2 (mkConst ``notRefinesB) vXE vYE)))
          pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_relocRunE)
            #[idsE, k0E, mkNatLit m, cX, cYe, vXE, vYE, mXE, mYE, trYE, n0E,
              cert, hfin, hid, hv, hfixE, hT, hne])
      else if cYw.isAppOf ``Semantics.Config.ub then
        pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_relocRun_ub)
          #[idsE, k0E, mkNatLit m, cX, vXE, mXE, n0E, cYw.getArg! 0, cert, hfin, hid, hv])
      else do
        let hfixE ← hfixOf
        let vYE := cYw.getArg! 0
        let hb ← kernelTheorem (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
            (mkApp2 (mkConst ``notRefinesB) vXE vYE) (mkConst ``Bool.true))
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let hne := mkApp3 (mkConst ``not_isRefinedBy_of_notRefinesB) vXE vYE hb
        pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_relocRun_halted)
          #[idsE, k0E, mkNatLit m, cX, vXE, vYE, mXE, cYw.getArg! 1, n0E,
            cert, hfin, hid, hv, hfixE, hne])
    dbg m!"DTSTEP reloc-closing"
    -- abstract the local hypotheses the goal mentions, so the theorem is closed
    let fvs := (collectFVars (collectFVars {} goalTy) closing).fvarIds
    let lctx ← (← getMainGoal).withContext getLCtx
    let xs := (lctx.getFVarIds.filter fvs.contains).map mkFVar
    let pf0 ← (← getMainGoal).withContext do
      kernelTheorem (← mkForallFVars xs goalTy) (← mkLambdaFVars xs closing)
    let pf := mkAppN pf0 xs
    (← getMainGoal).assign pf
    replaceMainGoal []
    return (← getGoals).isEmpty
  catch e =>
    restoreState s
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
      dbgLog m!"DTSTUCK reloc-cert-error {e.toMessageData}"
    return false

/-- Certify a source whose steps take choices the oracle resolves (NaN payloads, `nsz` signs,
denormal flushing, ...) by all of its runs at once (`OracleRun`, `Config.IsRefinedBy.not_of_oracleRun`):
every step is choice-free in the syntactic sense, and the kernel decides the check with the
oracle sequence a free variable. Closes `¬ Config.IsRefinedBy ids cX cY`, with `cY` the target's
`.ub _` or `.halted vY m`, or the target's run with events (`tgt`). Returns `false` (goal
unchanged) when a run is not choice-free, does not halt, or a decision depends on a choice. -/
private def certifySourceByOracleRun (env : RefinementEnv) (w : WitnessCtx) (srcExpr argsExpr : Expr)
    (tgt : TargetCert := .replaced) : TacticM Bool :=
  withTheReader Core.Context (fun ctx =>
    { ctx with maxRecDepth := max ctx.maxRecDepth 100000, maxHeartbeats := 0 }) do
  let dbg (m : MessageData) : TacticM Unit := do
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m
  let some (cX, cY) ← getNotRefinedConfigs | do dbg m!"DTSTUCK orun-no-goal"; return false
  let src ← evalDefn srcExpr
  let args ← evalArgs argsExpr
  let cfg := env.cfg
  let c0 := initCallConfig cfg env.dl w.mem env.fns env.decls src args w.ext
  -- the run's length: every step running and choice-free, then halted
  let mut c := c0
  let mut steps : Nat := 0
  for _ in [:cfg.maxSteps] do
    match c with
    | .running _ =>
      if !c.nextChoiceFree then dbg m!"DTSTUCK orun-step {steps} {nextInstrDesc c}"; return false
      c := (execStep default c).2.1; steps := steps + 1
    | _ => break
  if !c.isHaltedB then dbg m!"DTSTUCK orun-final-not-halted"; return false
  let cYw ← whnfR cY
  -- the target's behaviour: an abort, or termination with events `trY` and value `vY`
  let abortY : Expr × Expr := match tgt with
    | .abortsEvented hY cYe .. => (cYe, hY)
    | _ => (cYw, mkApp (mkConst ``CanAbort.ub_self) (cYw.getArg! 0))
  let target? : Option (Expr × Expr × Expr × Expr × Expr) ← match tgt with
    | .evented hT cYe trY vY mY _ => pure (some (hT, cYe, trY, vY, mY))
    | .abortsEvented .. => pure none
    | _ =>
      if cYw.isAppOf ``Semantics.Config.ub then pure none
      else
        let vY := cYw.getArg! 0
        let mY := cYw.getArg! 1
        pure (some (mkApp2 (mkConst ``Terminates.halted_self) vY mY, cYw,
          mkApp (mkConst ``List.nil [0]) (mkConst ``TraceEvent), vY, mY))
  let osTy ← mkArrow (mkConst ``Nat) (mkConst ``OracleState)
  let nE := mkNatLit steps
  let reflTrue := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  -- `∀ os, F os = true`, proved by `fun os => rfl` (kernel evaluation with `os` free)
  let forallTrue (F : Expr → Expr) : MetaM (Expr × Expr) :=
    withLocalDeclD `os osTy fun os => do
      let ty ← mkForallFVars #[os] (mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (F os) (mkConst ``Bool.true))
      let pf ← mkLambdaFVars #[os] reflTrue
      return (ty, pf)
  let s ← saveState
  try
    let goalTy ← instantiateMVars (← getMainTarget)
    let idsE := goalTy.appArg!.getArg! 0
    let closing ← match target? with
      | none =>
        let (ty, pf) ← forallTrue fun os => mkApp3 (mkConst ``oracleRunHalts) nE cX os
        let hchk ← kernelTheorem ty pf
        pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_oracleRun_abort)
          #[idsE, nE, cX, abortY.1, hchk, abortY.2])
      | some (hT, cYe, trYE, vYE, mYE) =>
        let (ty, pf) ← forallTrue fun os => mkAppN (mkConst ``oracleRunCheck) #[nE, cX, trYE, vYE, os]
        let hchk ← kernelTheorem ty pf
        pure (mkAppN (mkConst ``Config.IsRefinedBy.not_of_oracleRun)
          #[idsE, nE, cX, cYe, trYE, vYE, mYE, hchk, hT])
    dbg m!"DTSTEP orun-cert-done {steps}"
    -- abstract the local hypotheses the goal mentions, so the theorem is closed
    let fvs := (collectFVars (collectFVars {} goalTy) closing).fvarIds
    let lctx ← (← getMainGoal).withContext getLCtx
    let xs := (lctx.getFVarIds.filter fvs.contains).map mkFVar
    let pf0 ← (← getMainGoal).withContext do
      kernelTheorem (← mkForallFVars xs goalTy) (← mkLambdaFVars xs closing)
    (← getMainGoal).assign (mkAppN pf0 xs)
    replaceMainGoal []
    return true
  catch e =>
    restoreState s
    dbg m!"DTSTUCK orun-cert-error {e.toMessageData}"
    return false

/-- Unfold the initial configurations in a refutation goal so the concrete stepper can see them. -/
private def unfoldInitConfigs : TacticM Unit := do
  evalTactic (← `(tactic|
    simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
      AST.Definition.atVScale_of_hasScalable_false,
      applyByValCopies, applyByValCopies.go, splitPhis,
      RegisterValue.matchesType, byvalDeferredAttrs, applyValueAttrsPure, applyValueAttrsSeq, reduceOrderValueAttrs,
      withSiteAttrs_nil,
      List.length_nil, List.length_cons, List.any_nil, List.any_cons,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none,
      Bool.or_self, Bool.or_false, Bool.false_or, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, ite_self, List.isEmpty_nil,
      Bool.not_true, Bool.not_false, beq_self_eq_true]))

private unsafe def evalExtImpl (e : Expr) : MetaM ExtEnv :=
  Lean.Meta.evalExpr ExtEnv (mkConst ``ExtEnv) e

@[implemented_by evalExtImpl]
private def evalExt (_ : Expr) : MetaM ExtEnv :=
  throwError "evalExt requires compiled VM"

private unsafe def evalTopLevelImpl (e : Expr) : MetaM AST.TopLevel :=
  Lean.Meta.evalExpr AST.TopLevel (mkConst ``AST.TopLevel) e

@[implemented_by evalTopLevelImpl]
private def evalTopLevel (_ : Expr) : MetaM AST.TopLevel :=
  throwError "evalTopLevel requires compiled VM"

private unsafe def evalGlobalsImpl (e : Expr) : MetaM (List (String × List Nat)) :=
  Lean.Meta.evalExpr (List (String × List Nat))
    (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String)
      (mkApp (mkConst ``List [0]) (mkConst ``Nat)))) e

@[implemented_by evalGlobalsImpl]
private def evalGlobals (_ : Expr) : MetaM (List (String × List Nat)) :=
  throwError "evalGlobals requires compiled VM"

private unsafe def evalPlacementsImpl (e : Expr) : MetaM (List (String × Pointer)) :=
  Lean.Meta.evalExpr (List (String × Pointer))
    (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Pointer))) e

@[implemented_by evalPlacementsImpl]
private def evalPlacements (_ : Expr) : MetaM (List (String × Pointer)) :=
  throwError "evalPlacements requires compiled VM"

/-- Prove `⊢ ¬ (src ⊒ tgt)` given an explicit `Expr` of type `List RegisterValue` (the arguments),
optionally one of type `ExtEnv` (the external functions' behaviour; default: every call returns
zero and writes nothing) and optionally one of type `AST.TopLevel` (a module whose initialized
memory, its globals, is the initial memory, `moduleMem`; default: empty memory). -/
def proveDisproofWithExpr (argsExpr : Expr) (extExpr? : Option Expr := none)
    (modExpr? : Option Expr := none) (globalsExpr? : Option Expr := none)
    (hints : List Nat := []) (placementsExpr? : Option Expr := none) : TacticM Unit := do
  -- Unfold named `Definition` constants (if any) so `ArgValuesWellFormed` and `initCallConfig` reduce.
  let (envE, srcExpr, tgtExpr) ← extractNotDefRefines
  let env ← evalEnv envE
  let extExpr := extExpr?.getD (mkConst ``Semantics.ExtEnv.default)
  let ext ← evalExt extExpr
  let (memExpr, memWf, mem) ← match modExpr? with
    | none => pure (mkConst ``MemoryState.empty, mkConst ``MemoryState.empty_wf, ({} : MemoryState))
    | some modE =>
      let cfgE := mkApp (mkConst ``RefinementEnv.cfg) envE
      let dlE := mkApp (mkConst ``RefinementEnv.dl) envE
      pure (mkApp3 (mkConst ``moduleMem) modE cfgE dlE, mkApp3 (mkConst ``moduleMem_wf) modE cfgE dlE,
        moduleMem (← evalTopLevel modE) env.cfg env.dl)
  -- the counterexample's contents of globals, written over that memory
  let (memExpr, memWf, mem) ← match globalsExpr? with
    | none => pure (memExpr, memWf, mem)
    | some gsE =>
      pure (mkApp2 (mkConst ``MemoryState.fillGlobals) memExpr gsE,
        mkApp3 (mkConst ``MemoryState.fillGlobals_wf) memExpr memWf gsE,
        mem.fillGlobals (← evalGlobals gsE))
  -- the counterexample's addresses of globals (e.g. an `extern_weak` global at null)
  let (memExpr, memWf, mem) ← match placementsExpr? with
    | none => pure (memExpr, memWf, mem)
    | some psE =>
      pure (mkApp2 (mkConst ``MemoryState.placeGlobals) memExpr psE,
        mkApp3 (mkConst ``MemoryState.placeGlobals_wf) memExpr memWf psE,
        mem.placeGlobals (← evalPlacements psE))
  -- `nextAllocId` above every allocation id the witness names: a pointer to an object the memory
  -- lacks is to a dead object, not to a future one (`MemoryState.noFutureIdsB`)
  let (memExpr, memWf, mem) ← do
    let args ← evalArgs argsExpr
    if mem.noFutureIdsB args then pure (memExpr, memWf, mem)
    else pure (mkApp2 (mkConst ``MemoryState.coverIds) memExpr argsExpr,
      mkApp3 (mkConst ``MemoryState.coverIds_wf) memExpr memWf argsExpr, mem.coverIds args)
  let w : WitnessCtx := { ext, mem, memWf, hints }
  for e in #[srcExpr, tgtExpr] do
    if let some nm := e.getAppFn.constName? then
      if nm != ``AST.Definition.mk then
        let id := mkIdent nm
        try evalTactic (← `(tactic| dsimp only [$id:ident])) catch _ => pure ()
  let witnessTerm ← Lean.PrettyPrinter.delab argsExpr
  let envStx ← Term.exprToSyntax envE
  let extStx ← Term.exprToSyntax extExpr
  let memStx ← Term.exprToSyntax memExpr
  let memWfStx ← Term.exprToSyntax memWf
  evalTactic (← `(tactic|
    refine Definition.IsRefinedByIn.not_of_witness (env := $envStx) (ext := $extStx)
      (initMem := $memStx) $memWfStx $witnessTerm ?_ ?_ ?_ ?_ ?_))
  -- the environment's fields, so the entry configurations are concrete
  try evalTactic (← `(tactic| simp only [RefinementEnv.default] at *)) catch _ => pure ()
  -- Goal 1: ArgValuesWellFormed
  focus (evalTactic (← `(tactic|
    (simp [Semantics.Definition.ArgValuesWellFormed,
           AST.LlvmType.atVScale, AST.LlvmType.atVScaleList, AST.LlvmRetType.atVScale,
           Semantics.RegisterValue.WellFormedForList,
           Semantics.RegisterValue.WellFormedFor,
           Semantics.RegisterValue.WellFormedForUniform]; done))))
  -- Goal 2: the witness environment is monotone (the default one, or one returning scalars)
  focus (evalTactic (← `(tactic|
    first
    | exact ExtEnv.default_monotone
    | exact ExtEnv.ofResults_monotone _ rfl)))
  -- Goal 3: the witness's pointers are as wide as the layout's
  focus (evalTactic (← `(tactic| first | rfl | decide)))
  -- Goal 4: the witness names no future allocation (by kernel evaluation: the memory's maps are
  -- built by well-founded recursion, which `decide`'s evaluation does not unfold)
  focus (evalTactic (← `(tactic| first | rfl | decide +kernel)))
  -- Goal 5: ¬ Config.IsRefinedBy ...
  let s0 ← saveState
  -- 1. Certify both sides by execution: the target's behaviour from an interpreter run
  --    (`runSteps_sound`), the source's whole behaviour from a kernel-checked deterministic run
  --    (`DetRun`, for any instruction whose step takes no choice).
  let ok1 ← tryCatchRuntimeEx
    (do
      match ← replaceTargetByExecution env w srcExpr tgtExpr argsExpr with
      | .failed => pure false
      -- the source's certificates, most specific first: one deterministic run (`DetRun`), one run
      -- for every placement of its objects (`RelocRun`), every run for every oracle (`OracleRun`)
      | .replaced =>
        if ← certifySourceByExecution env w srcExpr argsExpr then pure true
        else if ← certifySourceByRelocation env w srcExpr argsExpr then pure true
        else certifySourceByOracleRun env w srcExpr argsExpr
      -- a target with events: the source by a relocated run with events, or every oracle run
      | t@(.evented ..) | t@(.abortsEvented ..) =>
        if ← certifySourceByRelocation env w srcExpr argsExpr t then pure true
        else certifySourceByOracleRun env w srcExpr argsExpr t)
    (fun e => do
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK path1 {e.toMessageData}"
      pure false)
  if ok1 then return
  restoreState s0
  -- the fallbacks below have their own heartbeat budget, from where they start (certification
  -- above runs unbounded, and its heartbeats would otherwise count against them)
  -- the lemma-based stepping (2, 3) does not cover runs with events (calls of external functions);
  -- the symbolic execution of (4) does
  let evented ← withCurrHeartbeats do
    let silent (d : Expr) : TacticM Bool := do
      let c := initCallConfig env.cfg env.dl w.mem env.fns env.decls (← evalDefn d) (← evalArgs argsExpr) w.ext
      return (runEvents env.cfg.maxSteps c).isEmpty
    return !(← silent srcExpr) || !(← silent tgtExpr)
  -- with events, only a source with choices is left to (4) (a choice-free one was certified, or
  -- not, by its run in (1))
  if evented then
    let c := initCallConfig env.cfg env.dl w.mem env.fns env.decls (← evalDefn srcExpr)
      (← evalArgs argsExpr) w.ext
    if !takesChoice c env.cfg.maxSteps then
      throwError "llvm_disprove: could not close refutation goal with witness {argsExpr}"
  -- 2. Step both sides with the deterministic-step lemmas (sources with choices the lemmas cover).
  let ok2 ← if evented then pure false else
    tryCatchRuntimeEx
      (do unfoldInitConfigs; runConcreteRefutation 256; pure (← getGoals).isEmpty)
      (fun _ => pure false)
  if ok2 then return
  restoreState s0
  -- 3. The target by execution, the source with the deterministic-step lemmas.
  if !evented then (tryCatchRuntimeEx (do
    if (← replaceTargetByExecution env w srcExpr tgtExpr argsExpr) matches .replaced then
      unfoldInitConfigs
      strongConcreteSimp.set true
      try runConcreteRefutation 4096 finally strongConcreteSimp.set false
      if (← getGoals).isEmpty then return
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
        let desc : ConcreteAction → String
          | .halted => "halted" | .ub => "ub" | .instr n => s!"instr {n}" | .term n => s!"term {n}"
          | .unknown => "unknown"
        match ← getNotRefinedConfigs with
        | some (cX, cY) =>
          dbgLog m!"DTSTUCK left={desc (← inspectConcreteConfig cX)} right={desc (← inspectConcreteConfig cY)}"
        | none => dbgLog m!"DTSTUCK goal={← getMainTarget}"
    else if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
      dbgLog m!"DTSTUCK target-not-certified")
    (fun e => do
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK error {e.toMessageData}"))
  restoreState s0
  -- 4. The target by execution, the source for every choice: `Config.Avoids` by symbolic
  -- execution (its choices become universally quantified variables). What remains is about bit
  -- vectors in those variables: closed by the standard closers, or left (`llvm_disprove.leaveGoals`).
  let leave := llvm_disprove.leaveGoals.get (← getOptions)
  -- after the target's behaviour is fixed and the configurations unfolded: the source avoids it
  -- by symbolic execution, and the leaves (bit vectors in the choice variables) are closed
  let avoidsRest : TacticM Bool := do
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-unfolded {← getMainTarget}"
    evalTactic (← `(tactic| llvm_symexec))
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-symexec {(← getGoals).length}"
    -- a goal still about configurations means the execution got stuck
    for g in ← getGoals do
      if (← instantiateMVars (← g.getType)).isAppOf ``Config.Avoids then
        if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
          let c := (← instantiateMVars (← g.getType)).getArg! 1
          let d ← g.withContext do
            match ← inspectConcreteConfig c with
            | .instr n => pure s!"instr {n}" | .term n => pure s!"term {n}" | .halted => pure "halted"
            | .ub => pure "ub" | .unknown => pure "unknown"
          dbgLog m!"DTSTUCK avoids-stuck {d}"
        return false
    -- the leaves: the source's value (bit vectors in the choice variables) is not the target's
    evalTactic (← `(tactic| all_goals (try llvm_simp)))
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-simp {← getGoals}"
    -- each closer within the default budget (a false leaf, a target value the source can
    -- produce, must fail fast)
    let mut left : List MVarId := []
    for g in ← getGoals do
      setGoals [g]
      let s ← saveState
      let closed ← withCurrHeartbeats <| withTheReader Core.Context
          (fun ctx => { ctx with maxHeartbeats := 200000 * 1000 }) <|
        tryCatchRuntimeEx (do evalTactic (← `(tactic| first | decide | bv_omega | grind)); pure (← getGoals).isEmpty)
          (fun _ => pure false)
      if closed then continue
      restoreState s
      left := left ++ [g]
    setGoals left
    if (← getGoals).isEmpty then return true
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then
      dbgLog m!"DTSTEP avoids-left {(← getGoals).length}"
      for g in ← getGoals do
        dbgLog m!"DTLEAF {← g.withContext do ppExpr (← instantiateMVars (← g.getType))}"
    if !leave then return false
    -- with `leaveGoals` (where `bv_decide` is accepted), decide the leaves here: a false leaf
    -- means this target run is one the source has, and the next candidate is tried
    for g in left do
      setGoals [g]
      let ok ← tryCatchRuntimeEx (do evalTactic (← `(tactic| bv_decide)); pure (← getGoals).isEmpty)
        (fun _ => pure false)
      if !ok then
        if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-leaf-refuted"
        return false
    setGoals []
    return true
  let attempt (oracle? : Option (OracleState × Expr)) : TacticM Bool :=
    withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := ctx.maxHeartbeats * 50 }) <| tryCatchRuntimeEx (do
    match ← replaceTargetByExecution env w srcExpr tgtExpr argsExpr oracle? with
    | .replaced => pure ()
    | .evented hT _ _ vYE mYE tr => do
      -- a target that terminates after events: the source avoids that termination, its events
      -- (as literals: the source's event steps meet them one by one) and its value
      let some trE := quoteTrace? tr | return false
      let vY ← unsafe evalExpr RegisterValue (mkConst ``RegisterValue) vYE
      unless vY matches .bv .. | .float .. do return false
      let g ← getMainGoal
      let goalTy ← instantiateMVars (← g.getType)
      let inner := goalTy.appArg!
      let ids := inner.getArg! 0
      let cX := inner.getArg! 1
      let hTE ← instantiateMVars hT
      let hTTy ← inferType hTE
      -- `Terminates cY tr v m` with the literals (definitionally the run's)
      let hTTy' := mkAppN (mkConst ``Semantics.Terminates)
        #[hTTy.getArg! 0, trE, quoteRegisterValue vY, mYE]
      let hT' ← mkExpectedTypeHint hTE hTTy'
      let b := mkApp3 (mkConst ``TargetBehaviour.terminates) trE (quoteRegisterValue vY) mYE
      let av ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Config.Avoids) ids cX b)
      g.assign (mkAppN (mkConst ``Config.IsRefinedBy.not_of_avoids)
        #[ids, cX, hTTy.getArg! 0, trE, quoteRegisterValue vY, mYE, hT', av])
      let (_, g') ← av.mvarId!.generalize #[{ expr := mYE, xName? := some `memY }]
      replaceMainGoal [g']
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-evented-start"
      unfoldInitConfigs
      return ← avoidsRest
    | _ => return false
    let some (cX, cY) ← getNotRefinedConfigs | return false
    let cY ← whnfR cY
    -- the target's value as a literal (the replacement leaves the run's result unevaluated); the
    -- kernel checks the definitional equality with the whole proof
    if cY.isAppOf ``Semantics.Config.halted then
      let v ← unsafe evalExpr RegisterValue (mkConst ``RegisterValue) (cY.getArg! 0)
      match v with
      | .bv .. | .float .. =>
        let goalTy ← instantiateMVars (← getMainTarget)
        let ids := goalTy.appArg!.getArg! 0
        let cY' := mkApp2 (mkConst ``Semantics.Config.halted) (quoteRegisterValue v) (cY.getArg! 1)
        let g' ← (← getMainGoal).replaceTargetDefEq
          (mkNot (mkApp3 (mkConst ``Config.IsRefinedBy) ids cX cY'))
        replaceMainGoal [g']
      | _ => return false
    if cY.isAppOf ``Semantics.Config.ub then
      evalTactic (← `(tactic| refine Config.IsRefinedBy.not_of_avoids_abort (AbortsAfter.ub _) ?_))
    else if cY.isAppOf ``Semantics.Config.halted then
      evalTactic (← `(tactic| refine Config.IsRefinedBy.not_of_avoids (Terminates.halted_self _ _) ?_))
      -- the target's final memory (an unevaluated run) plays no part in a value mismatch
      let g ← getMainGoal
      let ty ← instantiateMVars (← g.getType)
      let b := ty.getArg! 2
      if b.isAppOfArity ``TargetBehaviour.terminates 3 then
        let (_, g') ← g.generalize #[{ expr := b.getArg! 2, xName? := some `memY }]
        replaceMainGoal [g']
    else return false
    if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTEP avoids-start"
    unfoldInitConfigs
    avoidsRest)
    (fun e => do
      if (← IO.getEnv "LNL_DISPROVE_DEBUG").isSome then dbgLog m!"DTSTUCK avoids-error {e.toMessageData}"
      pure false)
  -- the candidate target runs: the one that tells the sides apart under the source's default
  -- run, then one per other outcome of the candidate oracles (`targetOracleSources`)
  let tgtD ← evalDefn tgtExpr
  let srcD ← evalDefn srcExpr
  let args ← evalArgs argsExpr
  let c0 := initCallConfig env.cfg env.dl w.mem env.fns env.decls tgtD args w.ext
  let outcome (o : OracleState) : String :=
    match (runCounting env.cfg.maxSteps 0 o c0).1 with
    | .halted v _ => s!"h{(quoteRegisterValue v).dbgToString}"
    | .ub _ => "ub"
    | _ => "other"
  let mut seen : List String := []
  let mut cands : List (Option (OracleState × Expr)) := [none]
  for (o, oE) in (targetOracleSources w.hints srcD tgtD).flatMap (·.oracles) do
    if cands.length ≥ 12 then break
    let k := outcome o
    if k == "other" || seen.contains k then continue
    seen := seen ++ [k]
    cands := cands ++ [some (o, oE)]
  let mut ok4 := false
  for cand in cands do
    restoreState s0
    if ← attempt cand then
      ok4 := true
      break
  if ok4 then return
  restoreState s0
  throwError "llvm_disprove: could not close refutation goal with witness {argsExpr}"

end LeanNanoLlvm.Refinement
