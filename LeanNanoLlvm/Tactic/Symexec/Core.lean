import Lean
import LeanNanoLlvm.Refinement.Lemmas

/-! # Symbolic Execution Core: Script Recording, `llvm_intro`, Inspection, and Post-Step Simplification -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

section Tactics

open Lean Meta Elab Tactic

/-- `llvm_guard tac` runs `tac` and turns a runtime exception (such as `maximum recursion depth`,
    which `rfl` or `decide` can raise on `BitVec` goals with large literals) into an ordinary
    failure. `try` and `first` do not catch runtime exceptions, so without this guard one such
    closer aborts the whole tactic instead of leaving the goal open. -/
elab "llvm_guard " t:tacticSeq : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun e => do
    restoreState s
    if e.isRuntime then throwError "llvm_guard: {e.toMessageData}" else throw e

/-! ### Script recording (for `llvm_refine??`)

When the option `llvm.recordScript` is set, every step the pipeline takes is recorded as a
surface tactic together with the goal it ran on and the goals it produced. `llvm_refine??`
turns these records into a nested proof script. A record is an info message tagged
`scriptTag`, so that backtracking (`restoreState`) discards the records of abandoned attempts
together with the attempt itself; `llvm_refine??` removes the records from the message log
before it finishes. Inside a recorded step, nested steps are not recorded. -/

/-- The tag of a step record in the message log. -/
def scriptTag : Name := `LeanNanoLlvm.Refinement.scriptStep

/-- Are steps being recorded at this point (recording on, and not inside a recorded step)? -/
def recordingScript : CoreM Bool := do
  let o ← getOptions
  return o.getBool `llvm.recordScript && !o.getBool `llvm.inStep

/-- Record that `text` turned goal `g` into the goals `outs`. An empty `text` records that `g`
    was replaced by `outs` without a visible step. -/
def recordStep (g : MVarId) (outs : List MVarId) (text : String) : CoreM Unit := do
  if !(← recordingScript) then return
  let sep := "\x1f"
  let enc := s!"{g.name}{sep}{",".intercalate (outs.map (toString ·.name))}{sep}{text}"
  logInfo (.tagged scriptTag (MessageData.ofFormat (format enc)))

/-- Source text of a tactic, with hygienic suffixes removed so that it can be pasted. -/
def showTactic (stx : Syntax) : CoreM String := do
  let stx := stx.rewriteBottomUp fun
    | .ident info raw n pre => .ident info raw n.eraseMacroScopes pre
    | s => s
  return toString (← PrettyPrinter.ppTactic ⟨stx⟩)

/-- `evalTactic`, recording the step (see above) when recording is on. `display?` overrides
    the recorded text. -/
def evalStep (stx : Syntax) (display? : Option String := none) : TacticM Unit := do
  if !(← recordingScript) then return ← evalTactic stx
  match ← getGoals with
  | [] => evalTactic stx
  | g :: rest =>
    withOptions (fun o => o.setBool `llvm.inStep true) (evalTactic stx)
    let outs := (← getGoals).filter (!rest.contains ·)
    recordStep g outs (← match display? with | some d => pure d | none => showTactic stx)

/-- Run `act`, restoring tactic state and returning `false` if it throws. -/
def tryStep (act : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try act; return true
  catch _ => restoreState s; return false

/-- Append a timestamped diagnostic line to `$LNL_SYMEXEC_LOG` when that env var is set. -/
def symexecLog (mkMsg : Unit → TacticM String) : TacticM Unit := do
  if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"{← IO.monoMsNow} {← mkMsg ()}"
    h.flush

/-- Print a diagnostic line to stderr when `$LNL_SYMEXEC_DEBUG` is set. -/
def symexecDebug (mkMsg : Unit → TacticM String) : TacticM Unit := do
  if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then
    IO.eprintln (← mkMsg ())

/-- Require at least `n` open goals, throwing `msg` otherwise. -/
def expectGoalsAtLeast (n : Nat) (msg : String) : TacticM (List MVarId) := do
  let gs ← getGoals
  if gs.length < n then throwError "{msg}"
  return gs

/-- Run `tac` on the main goal, returning `true` if it closed or changed the target, and restoring
    tactic state on error. -/
def trySimpProgress (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let before ← instantiateMVars (← getMainTarget)
  try
    tac
    if (← getGoals).isEmpty then return true
    return (← instantiateMVars (← getMainTarget)) != before
  catch _ =>
    restoreState s
    return false

/-- Extract head definition names of `x` and `y` in `Definition.IsRefinedBy*` (when they are
    user-defined constants rather than raw `AST.Definition.mk` constructors). -/
def getRefinementDefConsts : TacticM (List Name) := do
  let goal ← instantiateMVars (← getMainTarget)
  let fn := goal.getAppFn
  let args := goal.getAppArgs
  let pair? : Option (Expr × Expr) :=
    if fn.isConstOf ``HRefinement.IsRefinedBy && args.size ≥ 5 then
      some (args[3]!, args[4]!)
    else if fn.isConstOf ``Definition.IsRefinedBy && args.size ≥ 2 then
      some (args[0]!, args[1]!)
    else if fn.isConstOf ``Definition.IsRefinedByWith && args.size ≥ 4 then
      some (args[2]!, args[3]!)
    else if fn.isConstOf ``Definition.IsRefinedByIn && args.size ≥ 3 then
      some (args[1]!, args[2]!)
    else none
  let mut names : List Name := []
  if let some (x, y) := pair? then
    for e in [x, y] do
      let h := e.getAppFn
      if let .const nm _ := h then
        if nm != ``AST.Definition.mk && !names.contains nm then
          names := nm :: names
  return names

/-- Unpack the argument hypothesis after the `wellFormedFor*_iff` rewrites: `∃` become variables
(the values of scalars and vector lanes, in order, are named `arg0`, `arg1`, ...), `∧` are split,
and equations of a variable are substituted. `fuel` bounds the nesting depth of the hypothesis
(about three levels per scalar or lane: `∃`, `∧`, `=`). -/
def destructArgs : Nat → FVarId → IO.Ref Nat → TacticM Unit
  | 0, _, _ => throwError "llvm_intro: argument hypothesis nested deeper than the bound"
  | fuel + 1, h, idx => do
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← h.getType))
    if ty.isAppOfArity ``Exists 2 then
      let d := ty.appFn!.appArg!
      let isVal := d.isAppOf ``PoisonOr || d.isAppOf ``FloatW || d.isAppOf ``IntW
      let nm ← if isVal then do
          let k ← idx.get; idx.set (k + 1); pure (Name.mkSimple s!"arg{k}")
        else pure (← g.withContext (return (← getLCtx).getUnusedName `v_arg))
      let hn ← g.withContext (return (← getLCtx).getUnusedName `h_arg)
      let xId := mkIdent nm
      let hId := mkIdent hn
      let hOld := mkIdent (← g.withContext (return (← h.getDecl).userName))
      evalStep (← `(tactic| obtain ⟨$xId:ident, $hId:ident⟩ := $hOld:ident))
      let h' ← (← getMainGoal).withContext do return ((← getLCtx).findFromUserName? hn).map (·.fvarId)
      if let some h' := h' then destructArgs fuel h' idx
    else if ty.isAppOfArity ``And 2 then
      let g ← getMainGoal
      let (n1, n2) ← g.withContext do
        let l ← getLCtx
        let a := l.getUnusedName `h_arg
        pure (a, (l.getUnusedName a).appendIndexAfter 1)
      let hOld := mkIdent (← g.withContext (return (← h.getDecl).userName))
      let i1 := mkIdent n1
      let i2 := mkIdent n2
      evalStep (← `(tactic| obtain ⟨$i1:ident, $i2:ident⟩ := $hOld:ident))
      for n in [n1, n2] do
        let f ← (← getMainGoal).withContext do return ((← getLCtx).findFromUserName? n).map (·.fvarId)
        if let some f := f then destructArgs fuel f idx
    else if ty.isAppOfArity ``Eq 3 then
      let hOld := mkIdent (← g.withContext (return (← h.getDecl).userName))
      discard <| tryStep (evalStep (← `(tactic| subst $hOld:ident)))
    else if ty.isConstOf ``True then
      let hOld := mkIdent (← g.withContext (return (← h.getDecl).userName))
      discard <| tryStep (evalStep (← `(tactic| clear $hOld:ident)))

/-- `llvm_intro` unpacks `Definition.IsRefinedBy*`, discharges `SignatureCompatible` via `rfl`,
    introduces `initMem`, `args`, `ext` and the hypotheses (`hwfMem`, `hargs`, `hmono`: the
    environment is monotone), destructures `args` for any arity `0..N`, and reduces
    `initCallConfig` on both source and target to `.running` configurations. -/
elab "llvm_intro" : tactic => do
  let defNames ← getRefinementDefConsts
  evalStep (← `(tactic|
    dsimp only [HRefinement.IsRefinedBy, Refinement.IsRefinedBy, instHRefinementOfRefinement,
      Definition.IsRefinedBy, Definition.IsRefinedByWith, Definition.IsRefinedByIn]))
  evalStep (← `(tactic| refine ⟨rfl, ?_⟩))
  let initMemId := mkIdent `initMem
  let argsId := mkIdent `args
  let hwfMemId := mkIdent `hwfMem
  let hargsId := mkIdent `hargs
  let extId := mkIdent `ext
  let hmonoId := mkIdent `hmono
  let hptrwId := mkIdent `hptrw
  let hidsId := mkIdent `hids
  evalStep (← `(tactic|
    intro $initMemId:ident $argsId:ident $extId:ident $hwfMemId:ident $hargsId:ident $hmonoId:ident
      $hptrwId:ident $hidsId:ident))
  for nm in defNames do
    let id := mkIdent nm
    discard <| tryStep (evalStep (← `(tactic| dsimp only [$id:ident] at $hargsId:ident ⊢)))
  evalStep (← `(tactic|
    simp only [Semantics.Definition.ArgValuesWellFormed,
      AST.LlvmType.atVScale, AST.LlvmType.atVScaleList, AST.LlvmRetType.atVScale,
      RegisterValue.wellFormedForList_cons_iff, RegisterValue.wellFormedForList_nil_iff,
      RegisterValue.wellFormedFor_int_iff, RegisterValue.wellFormedFor_float_iff,
      RegisterValue.wellFormedFor_ptr_iff, RegisterValue.wellFormedFor_vector_iff,
      RegisterValue.wellFormedLanes_succ_iff, RegisterValue.wellFormedLanes_zero_iff] at $hargsId:ident))
  let hargsF ← (← getMainGoal).withContext do
    return ((← getLCtx).findFromUserName? `hargs).map (·.fvarId)
  if let some f := hargsF then destructArgs 4096 f (← IO.mkRef 0)
  -- no future allocation ids: the arguments' part evaluates for scalar arguments, leaving the
  -- memory's part (which does not mention the arguments, so they can be reverted)
  try evalStep (← `(tactic|
    simp only [MemoryState.noFutureIdsB_cons, RegisterValue.idsBelowListB_cons,
      RegisterValue.idsBelowListB_nil, RegisterValue.idsBelowB_bv, RegisterValue.idsBelowB_float,
      RegisterValue.idsBelowB_ptr_poison, Bool.and_true] at $hidsId:ident))
  catch _ => pure ()
  evalStep (← `(tactic|
    simp only [initCallConfig, mkEntryFrameWithMem, mkEntryFrame, bindFrameArgs, bindFrameArgs.go,
      AST.Definition.atVScale_of_hasScalable_false,
      applyByValCopies, applyByValCopies.go, splitPhis,
      RegisterValue.matchesType, byvalDeferredAttrs, applyValueAttrsPure, applyValueAttrsSeq, reduceOrderValueAttrs,
      applySingleAttrPure_noundef_bv_value, applySingleAttrPure_noundef_bv_poison,
      applySingleAttrPure_range_bv_value, applySingleAttrPure_range_bv_poison, except_bind_ok, except_bind_error,
      withSiteAttrs_nil,
      List.length_nil, List.length_cons, List.any_nil, List.any_cons,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none,
      Bool.or_self, Bool.or_false, Bool.false_or, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, ite_self, List.isEmpty_nil,
      Bool.not_true, Bool.not_false, beq_self_eq_true]))

/-- Classification of the next action for a `Config` expression (O(1) AST head inspection). -/
inductive NextAction
  | ub
  | halted
  | instr (headConst : Name)
  | term (headConst : Name)
  | unknown

/-- Human-readable description of a `NextAction` for diagnostic logs. -/
def nextActionDesc : NextAction → String
  | .ub => "ub"
  | .halted => "halted"
  | .instr n => s!"instr {n.componentsRev.headD .anonymous}"
  | .term n => s!"term {n.componentsRev.headD .anonymous}"
  | .unknown => "unknown"

/-- Inspect a `Config` expression without triggering expensive `simp` calls. -/
def inspectConfig (c : Expr) : MetaM NextAction := do
  withTransparency .reducible do
    let c ← whnf c
    if c.isAppOf ``Config.ub then return .ub
    if c.isAppOf ``Config.halted then return .halted
    if !c.isAppOf ``Config.running then return .unknown
    let st ← whnf c.appArg!
    if !st.isAppOf ``MachineState.mk then return .unknown
    let stArgs := st.getAppArgs
    if stArgs.size < 1 then return .unknown
    let frames ← whnf stArgs[0]!
    if !frames.isAppOf ``List.cons then return .unknown
    let frame ← whnf frames.getAppArgs[1]!
    if !frame.isAppOf ``CallFrame.mk then return .unknown
    let fArgs := frame.getAppArgs
    if fArgs.size < 4 then return .unknown
    let remCode ← whnf fArgs[2]!
    let termPair ← whnf fArgs[3]!
    if remCode.isAppOf ``List.cons then
      let hd ← whnf remCode.getAppArgs[1]!
      if hd.isAppOf ``Prod.mk && hd.getAppArgs.size ≥ 4 then
        let instr ← whnf hd.getAppArgs[3]!
        if let .const nm _ := instr.getAppFn then
          return .instr nm
      return .unknown
    else if remCode.isAppOf ``List.nil then
      if termPair.isAppOf ``Prod.mk && termPair.getAppArgs.size ≥ 4 then
        let term ← whnf termPair.getAppArgs[3]!
        if let .const nm _ := term.getAppFn then
          return .term nm
      return .unknown
    else
      return .unknown

/-- Close `fn.findBlock? lbl = some ?blk` by `rfl` (which reduces `findBlock?` to `some blk`
without invoking the full `simp` set), falling back to `simp [AST.Definition.findBlock?]; rfl`. -/
def solveFindBlock : TacticM Unit := do
  let s ← saveState
  try evalStep (← `(tactic| rfl))
  catch _ =>
    restoreState s
    evalStep (← `(tactic| (simp only [AST.Definition.findBlock?, List.find?, ↓reduceIte]; rfl)))

/-- Close a goal of the form `∀ res, EvalPhis ... phis res ↔ res = .ok (?ups, mem)`. -/
def solveEvalPhis (fuel : Nat) : TacticM Unit := do
  match fuel with
  | 0 => throwError "solveEvalPhis: fuel exhausted"
  | fuel + 1 =>
    let s ← saveState
    try
      evalStep (← `(tactic| exact fun _ => EvalPhis.nil_iff))
    catch _ =>
      restoreState s
      evalStep (← `(tactic| intro res_phi; apply EvalPhis.cons_leaf_iff))
      let sFind ← saveState
      try evalStep (← `(tactic| rfl))
      catch _ =>
        restoreState sFind
        evalStep (← `(tactic| (simp [List.find?, -Prod.mk.injEq, -Option.some.injEq]; rfl)))
      evalStep (← `(tactic| ((try llvm_step); rfl)))
      solveEvalPhis fuel

private structure AfterStepSimpData where
  preThms : SimpTheorems
  mainThms : SimpTheorems
  simprocs : Simp.Simprocs

initialize afterStepSimpCache : IO.Ref (Option AfterStepSimpData) ← IO.mkRef none

private def getAfterStepSimpData : MetaM AfterStepSimpData := do
  if let some d ← afterStepSimpCache.get then
    return d
  let addEntry (thms : SimpTheorems) (n : Name) : MetaM SimpTheorems := do
    let info ← getConstInfo n
    if (← isProp info.type) then
      thms.addConst n
    else
      let mut t := thms
      for eq in (← getEqnsFor? n).getD #[] do
        t ← t.addConst eq
      return t.addDeclToUnfoldCore n
  let mut preThms : SimpTheorems := {}
  for n in #[``eq_self, ``iff_self, ``liftBinaryPure_bv, ``evalIntBinaryScalarPure,
      ``evalDivRemUB_ite_poison] do
    preThms ← addEntry preThms n
  let mut mainThms : SimpTheorems := {}
  for n in #[
    ``eq_self, ``iff_self,
    ``finishRegInstr, ``finishVoidInstr, ``CallFrame.advance, ``CallFrame.jumpTo,
    ``MachineState.withFrames, ``MachineState.withFramesAndMemory,
    ``commitPhiUpdates, ``freeAllocaList,
    ``applyRetFMFAndAttrsPure, ``applyValueAttrsPure, ``applyValueAttrsSeq, ``reduceOrderValueAttrs,
    ``withSiteAttrs, ``List.nil_append, ``List.cons_append,
    ``deadOnReturnWrites, ``List.zipIdx_cons, ``List.zipIdx_nil, ``List.filterMap_cons,
    ``List.filterMap_nil, ``List.contains_nil, ``List.foldl_nil, ``MemoryState.hide,
    ``canonicalizeGEPIndex, ``computePtrAddStep, ``Pointer.inObjectBounds,
    ``finishBuiltinCall, ``callNoReturn, ``CallFrame.noteCall, ``AST.DataLayout.getPointerLayout, ``List.find?_nil,
    ``reduceTypeAllocSize, ``reduceTypeStoreSize, ``reduceTypeSizeInBits, ``reduceTypeABIAlign,
    ``reduceTypePrefAlign, ``reduceGetPointerSizeInBits, ``reduceGetIndexSizeInBits,
    ``reduceGetAddressSizeInBits,
    ``liftBinaryPure_bv, ``evalIntBinaryScalarPure, ``evalICmpScalarPure_bv,
    ``evalSelectPure_bv, ``evalSelectPure_float, ``evalSelectPure_ptr,
    ``evalConversionExec_trunc, ``evalConversionExec_zext, ``evalConversionExec_sext,
    ``evalFloatUnaryExec_fneg_no_nsz, ``evalDivRemUB_ite_poison, ``evalDivRemUB, ``ite_except_ok,
    ``RegisterValue.poisonOf,
    ``bitvec_ofInt_ofNat, ``bitvec_ofInt_neg, ``bitvec_ofInt_negSucc,
    ``BitVec.ofNat_eq_ofNat,
    ``AST.LlvmType.scalarType, ``AST.FastMathFlags.any,
    ``Bool.or_self, ``Bool.false_eq_true,
    ``beq_self_eq_true, ``Config.ofError
  ] do
    mainThms ← addEntry mainThms n
  let mut simprocs : Simp.Simprocs := {}
  simprocs ← simprocs.add ``reduceIte false
  simprocs ← simprocs.add ``reduceDIte false
  let d : AfterStepSimpData := { preThms, mainThms, simprocs }
  afterStepSimpCache.set (some d)
  return d

/-- `llvm_simp_after_step` simplifies a `Config.IsRefinedBy` goal right after a symbolic step:
    it commits the step's frame and register updates and evaluates pure operations. -/
elab "llvm_simp_after_step" : tactic => do
  let g ← getMainGoal
  let d ← g.withContext getAfterStepSimpData
  let congr ← getSimpCongrTheorems
  let mut g := g
  let ty ← g.withContext do instantiateMVars (← g.getType)
  if (ty.find? fun e =>
      e.isConstOf ``liftBinaryPure || e.isConstOf ``evalIntBinaryScalarPure ||
      e.isConstOf ``evalDivRemUB).isSome then
    let preCtx ← g.withContext <| Simp.mkContext (config := {}) (simpTheorems := #[d.preThms])
      (congrTheorems := congr)
    match (← g.withContext <| Lean.Meta.simpTarget g preCtx).1 with
    | none => replaceMainGoal []; return
    | some g' => g := g'
  let mainCtx ← g.withContext <| Simp.mkContext (config := {}) (simpTheorems := #[d.mainThms])
    (congrTheorems := congr)
  match (← g.withContext <| Lean.Meta.simpTarget g mainCtx (simprocs := #[d.simprocs])).1 with
  | none => replaceMainGoal []
  | some g' => replaceMainGoal [g']

/-- Definitional normalization of the goal: projections of structure literals
(`{ frames := ..., dataLayout := dl }.dataLayout` ↦ `dl`) and `match`es on constructors, also
where `simp` cannot rewrite (a dependent position: a `getelementptr` index's width, ...). -/
def normalizeProjMatch : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty' ← Lean.Meta.transform ty (post := fun e => do
      if let some e' ← Lean.Meta.reduceProj? e.getAppFn then
        return .visit (mkAppN e' e.getAppArgs)
      if let some fn := e.getAppFn.constName? then
        if let some info ← getProjectionFnInfo? fn then
          -- a structure literal's field (not a type class's: `-1` stays `-1`)
          let structArg := e.getAppArgs.getD info.numParams (mkConst ``Unit)
          let env ← getEnv
          let isLit := structArg.getAppFn.constName?.any fun n => (env.find? n).any (·.isCtor)
          if !info.fromClass && isLit then
            if let some e' ← withTransparency .default <| unfoldDefinition? e then
              if let some e'' ← Lean.Meta.reduceProj? e'.getAppFn then
                return .visit (mkAppN e'' e'.getAppArgs)
        if let some info ← getMatcherInfo? fn then
          -- the discriminants evaluated (default transparency: `scalarType ty`, ...) first
          let args := e.getAppArgs
          let mut args' := args
          for i in [info.getFirstDiscrPos : info.getFirstDiscrPos + info.numDiscrs] do
            if h : i < args'.size then
              let d := args'[i]
              unless d.hasLooseBVars do
                let d' ← withTransparency .default <| whnf d
                let env ← getEnv
                let isCtor := (d'.getAppFn.constName?.any fun n =>
                    (env.find? n).any (·.isCtor))
                if isCtor then
                  args' := args'.set i d'
          let e := mkAppN e.getAppFn args'
          match ← Lean.Meta.reduceMatcher? e with
          | ReduceMatcherResult.reduced e' => return .visit e'
          | _ => pure ()
      return .continue)
    if ty' != ty then
      let g' ← g.replaceTargetDefEq ty'
      recordStep g [g'] "llvm_defeq_norm"
      replaceMainGoal [g']

/-- `llvm_defeq_norm`: `normalizeProjMatch` as a tactic. -/
elab "llvm_defeq_norm" : tactic => normalizeProjMatch

/-- An external call's event with its arguments as the environment sees them
(`noundefArgVals`, `maskNoCaptureArgs`) and its `nocapture` views (`argViews`) evaluated, so that
matching it against another event reaches the argument values. -/
def normEvent (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
    if x.isAppOfArity ``LeanNanoLlvm.Semantics.noundefArgVals 4 then
      -- without `undef` operands the values are unchanged
      let args := x.getAppArgs
      let c ← withTransparency .default <| whnf (← mkAppM ``LeanNanoLlvm.Semantics.anyUndefArg #[args[2]!])
      return if c.isConstOf ``Bool.false then .visit args[3]! else .continue
    let isMask := x.isAppOfArity ``LeanNanoLlvm.Semantics.maskNoCaptureArgs 4
    let isViews := x.isAppOfArity ``LeanNanoLlvm.Semantics.argViews 5
    unless isMask || isViews do return .continue
    -- `(List.range args.length).any (isNoCaptureArg cfg d siteAttrs)`, decided on the attributes
    let args := x.getAppArgs
    let (cfg, d, sa, vs) := if isMask then (args[0]!, args[1]!, args[2]!, args[3]!)
      else (args[0]!, args[2]!, args[3]!, args[4]!)
    let len ← mkAppM ``List.length #[vs]
    let pred ← mkAppM ``LeanNanoLlvm.Semantics.isNoCaptureArg #[cfg, d, sa]
    let cond ← mkAppM ``List.any #[← mkAppM ``List.range #[len], pred]
    let c ← withTransparency .default <| whnf cond
    if c.isConstOf ``Bool.false then
      if isMask then return .visit vs
      else return .done (← mkAppOptM ``List.nil #[some (← mkAppM ``Option #[mkConst ``LeanNanoLlvm.Semantics.ArgView])])
    return .continue)

/-- `normEvent` on the goal: the `noundef`-checked and masked arguments and views of external calls recorded in the
state's history, evaluated (definitionally). -/
private def normNoCaptureGoal : TacticM Unit := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless (ty.find? fun x => x.isAppOf ``LeanNanoLlvm.Semantics.maskNoCaptureArgs ||
      x.isAppOf ``LeanNanoLlvm.Semantics.noundefArgVals ||
      x.isAppOf ``LeanNanoLlvm.Semantics.argViews).isSome do return
  let ty' ← g.withContext <| normEvent ty
  if ty' != ty then
    let g' ← g.replaceTargetDefEq ty'
    recordStep g [g'] "llvm_norm_nocapture"
    replaceMainGoal [g']

/-- `llvm_norm_nocapture`: evaluate what an external call does to its arguments before the
environment sees them: the `noundef` checks (`noundefArgVals`) where no operand is `undef`, and the
`nocapture` masking (`maskNoCaptureArgs`, `argViews`) where no argument is `nocapture`. -/
elab "llvm_norm_nocapture" : tactic => normNoCaptureGoal

/-- Simplify a `Config.IsRefinedBy` goal immediately after taking a symbolic step. -/
def simpAfterStep : TacticM Unit := do
  discard <| tryStep normNoCaptureGoal
  try normalizeProjMatch catch e =>
    symexecLog fun _ => do return s!"  normalizeProjMatch failed: {(← e.toMessageData.toString).take 300}"
  -- `match`es on values that became constructors (after a split) and projections of literal
  -- structures (`{ frames := ..., dataLayout := dl }.dataLayout`), definitionally
  discard <| tryStep (evalStep (← `(tactic| dsimp only)))
  try evalStep (← `(tactic| llvm_simp_after_step))
  catch e =>
    symexecLog fun _ => do return s!"  simpAfterStep failed: {(← e.toMessageData.toString).take 300}"
end Tactics

end LeanNanoLlvm.Refinement
