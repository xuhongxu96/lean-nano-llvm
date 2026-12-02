import Lean
import LeanNanoLlvm.Refinement.Lemmas

/-!
# Symbolic Execution (`llvm_intro`, `llvm_symexec`, `llvm_guard`)

The first two layers of the refinement pipeline (see `LeanNanoLlvm.Refinement.Tactic` for the
whole pipeline and when to use each layer):

1. `llvm_intro`   — Unpacks `Definition.IsRefinedBy*`, checks signature compatibility, introduces
                    `initMem` and `args`, destructures `args` into `arg0`, `arg1`, ... for any
                    arity, and reduces `initCallConfig` on both sides to `.running` states.
2. `llvm_symexec` — Dispatches on the head AST constructor of the current instruction/terminator
                    to symbolically execute source and target (`intBinaryOp`, `icmp`, `select`,
                    `conversionOp`, `floatUnaryOp`, `freeze`, `br`, `condBr`, `switch`, `phi`,
                    `ret`, `retVoid`, `unreachable`), short-circuiting on source `.ub` / `CanAbort`
                    and reducing `.halted` vs `.halted` to `RegisterValue.IsRefinedBy .id retX retY`.
                    When a `condBr` depends on a symbolic `i1` value, it asks the step
                    lemma which value that is and case-splits on it; the case is kept as a
                    named hypothesis `h_br` (normalized from `BitVec.ofBool b` to a statement
                    about `b`). A goal it cannot advance stays as `Config.IsRefinedBy`.

`llvm_guard tac` is a helper used by the later layers: it turns runtime exceptions raised by
`tac` into ordinary failures.

All tactics produce standard kernel proof terms using only `{propext, Classical.choice,
Quot.sound}` (no `bv_decide`, `native_decide`, or `Lean.ofReduceBool`). The `simp_llvm` /
`simp_step` lemmas they rely on live in `LeanNanoLlvm.Refinement.Lemmas`.
-/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

/-! ### Symbolic Execution Tactics -/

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

/-- Extract head definition names of `x` and `y` in `Definition.IsRefinedBy*` (when they are
    user-defined constants rather than raw `AST.Definition.mk` constructors). -/
private def getRefinementDefConsts : TacticM (List Name) := do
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

/-- Fuel-bounded destructuring of `hargs` after rewriting with `wellFormedForList_*_iff`. -/
private def destructArgHyps (fuel idx : Nat) (hargsId : Ident) : TacticM Unit := do
  match fuel with
  | 0 => return ()
  | fuel + 1 =>
    let argId := mkIdent (Name.mkSimple s!"arg{idx}")
    let progressed ←
      try
        evalStep (← `(tactic|
          rcases $hargsId:ident with ⟨_, _, h_eq_args, ⟨$argId:ident, h_eq_val⟩, $hargsId:ident⟩;
          subst h_eq_val; subst h_eq_args))
        pure true
      catch _ =>
        try
          evalStep (← `(tactic| subst $hargsId:ident))
          pure false
        catch _ =>
          pure false
    if progressed then
      destructArgHyps fuel (idx + 1) hargsId

/-- Unpack the argument hypothesis after the `wellFormedFor*_iff` rewrites: `∃` become variables
(the values of scalars and vector lanes, in order, are named `arg0`, `arg1`, ...), `∧` are split,
and equations of a variable are substituted. `fuel` bounds the nesting depth of the hypothesis
(about three levels per scalar or lane: `∃`, `∧`, `=`). -/
private def destructArgs : Nat → FVarId → IO.Ref Nat → TacticM Unit
  | 0, _, _ => throwError "llvm_intro: argument hypothesis nested deeper than the bound"
  | fuel + 1, h, idx => do
    let g ← getMainGoal
    let ty ← g.withContext do whnfR (← instantiateMVars (← h.getType))
    if ty.isAppOfArity ``Exists 2 then
      let body := ty.appArg!
      let isVal ← g.withContext do
        let bty ← whnfR (← inferType body)
        match bty with
        | .forallE _ d _ _ => pure (d.isAppOf ``PoisonOr || d.isAppOf ``FloatW || d.isAppOf ``IntW)
        | _ => pure false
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
      try evalStep (← `(tactic| subst $hOld:ident)) catch _ => pure ()
    else if ty.isConstOf ``True then
      let hOld := mkIdent (← g.withContext (return (← h.getDecl).userName))
      try evalStep (← `(tactic| clear $hOld:ident)) catch _ => pure ()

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
    try evalStep (← `(tactic| dsimp only [$id:ident] at $hargsId:ident ⊢)) catch _ => pure ()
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
private inductive NextAction
  | ub
  | halted
  | instr (headConst : Name)
  | term (headConst : Name)
  | unknown

/-- Inspect a `Config` expression without triggering expensive `simp` calls. -/
private def inspectConfig (c : Expr) : MetaM NextAction := do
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
private def solveFindBlock : TacticM Unit := do
  let s ← saveState
  try evalStep (← `(tactic| rfl))
  catch _ =>
    restoreState s
    evalStep (← `(tactic| (simp only [AST.Definition.findBlock?, List.find?, ↓reduceIte]; rfl)))

/-- Close a goal of the form `∀ res, EvalPhis ... phis res ↔ res = .ok (?ups, mem)`. -/
private def solveEvalPhis (fuel : Nat) : TacticM Unit := do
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
    else if let some eqns ← getEqnsFor? n then
      let mut t := thms
      for eq in eqns do
        t ← t.addConst eq
      return t.addDeclToUnfoldCore n
    else
      thms.addDeclToUnfold n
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
    ``canonicalizeGEPIndex, ``computePtrAddStep, ``AST.DataLayout.getPointerLayout, ``List.find?_nil,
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
private def normalizeProjMatch : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let ty' ← Lean.Meta.transform ty (post := fun e => do
      if e.hasLooseBVars then return .continue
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
        if Lean.Meta.isMatcherCore (← getEnv) fn then
          -- the discriminants evaluated (default transparency: `scalarType ty`, ...) first
          let e ← match ← getMatcherInfo? fn with
            | some info =>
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
              pure (mkAppN e.getAppFn args')
            | none => pure e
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
(`maskNoCaptureArgs`) and its `nocapture` views (`argViews`) evaluated, so that matching it
against another event reaches the argument values. -/
private def normEvent (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun x => do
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
      if isMask then return .done vs
      else return .done (← mkAppOptM ``List.nil #[some (← mkAppM ``Option #[mkConst ``LeanNanoLlvm.Semantics.ArgView])])
    return .continue)

/-- `normEvent` on the goal: the masked arguments and views of external calls recorded in the
state's history, evaluated (definitionally). -/
private def normNoCaptureGoal : TacticM Unit := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  unless (ty.find? fun x => x.isAppOf ``LeanNanoLlvm.Semantics.maskNoCaptureArgs ||
      x.isAppOf ``LeanNanoLlvm.Semantics.argViews).isSome do return
  let ty' ← g.withContext <| normEvent ty
  if ty' != ty then
    let g' ← g.replaceTargetDefEq ty'
    recordStep g [g'] "llvm_norm_nocapture"
    replaceMainGoal [g']

/-- `llvm_norm_nocapture`: evaluate the `nocapture` masking of external calls' arguments
(`maskNoCaptureArgs`, `argViews`) where no argument is `nocapture`. -/
elab "llvm_norm_nocapture" : tactic => normNoCaptureGoal

/-- Simplify a `Config.IsRefinedBy` goal immediately after taking a symbolic step. -/
private def simpAfterStep : TacticM Unit := do
  try normNoCaptureGoal catch _ => pure ()
  try normalizeProjMatch catch e =>
    if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"{← IO.monoMsNow}   normalizeProjMatch failed: {(← e.toMessageData.toString).take 300}"
      h.flush
  -- `match`es on values that became constructors (after a split) and projections of literal
  -- structures (`{ frames := ..., dataLayout := dl }.dataLayout`), definitionally
  try evalStep (← `(tactic| dsimp only)) catch _ => pure ()
  try evalStep (← `(tactic| llvm_simp_after_step))
  catch e =>
    if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"{← IO.monoMsNow}   simpAfterStep failed: {(← e.toMessageData.toString).take 300}"
      h.flush

/-- Step the source (`cX`) side based on its O(1)-inspected `NextAction`. -/
private def stepSourceAction (act : NextAction) : TacticM Bool := do
  match act with
  | .ub =>
    try evalStep (← `(tactic| exact Config.IsRefinedBy.of_ub_left)); return true
    catch _ => return false
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.intBinaryOp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.icmp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.icmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.select then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.select_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.conversionOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.conversionOp_leaf_iff rfl rfl (by llvm_step; rfl) (fun _ => rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.floatUnaryOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.floatUnaryOp_leaf_iff rfl rfl (by llvm_step; rfl)
              (fun o => evalFloatUnaryExec_fneg_no_nsz _ rfl _ (by decide) _ o) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.freeze then
      let s ← saveState
      try
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.freeze_bv_val rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.unreachable then
      let s ← saveState
      try evalStep (← `(tactic| exact Config.IsRefinedBy.of_unreachable_left rfl rfl rfl)); return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.ret then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.ret_top_leaf_iff rfl rfl rfl rfl (by llvm_step; rfl) none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.retVoid then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine Config.IsRefinedBy.of_step_left
            ((Step.retVoid_top_iff rfl rfl rfl rfl none _).mpr ⟨rfl, rfl⟩) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.br then
      let s ← saveState
      try
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.br_det rfl rfl rfl))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.condBr then
      let s ← saveState
      let isPoison ←
        try
          evalStep (← `(tactic|
            apply Config.IsRefinedBy.of_canAbort;
            apply Step.condBr_poison_canAbort rfl rfl rfl;
            (try llvm_step); (try rfl); done))
          pure true
        catch _ =>
          restoreState s
          pure false
      if isPoison then return true
      let s2 ← saveState
      try
        evalStep (← `(tactic| apply Config.IsRefinedBy.of_step_left))
        evalStep (← `(tactic| apply Step.condBr_val_det rfl rfl rfl))
        evalStep (← `(tactic| (llvm_step; rfl)))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep; return true
      catch _ =>
        restoreState s2
        return false
    else if nm == ``AST.Terminator.switch then
      let s ← saveState
      let isPoison ←
        try
          evalStep (← `(tactic|
            apply Config.IsRefinedBy.of_canAbort;
            apply Step.switch_poison_canAbort rfl rfl rfl;
            (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done))
          pure true
        catch _ =>
          restoreState s
          pure false
      if isPoison then return true
      let s2 ← saveState
      try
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
        solveEvalPhis 16; simpAfterStep; return true
      catch _ =>
        restoreState s2
        return false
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
private def stepTargetAction (act : NextAction) (side : ForallSide := {}) : TacticM Bool := do
  let det := mkIdent side.detStep
  match act with
  | .instr nm =>
    if nm == ``AST.Instruction.intBinaryOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.intBinaryOp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.icmp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.icmp_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.select then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.select_leaf_iff rfl rfl (by llvm_step; rfl) (by llvm_step; rfl) (by llvm_step; rfl)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.conversionOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.conversionOp_leaf_iff rfl rfl (by llvm_step; rfl) (fun _ => rfl)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.floatUnaryOp then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.floatUnaryOp_leaf_iff rfl rfl (by llvm_step; rfl)
              (fun o => evalFloatUnaryExec_fneg_no_nsz _ rfl _ (by decide) _ o)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Instruction.freeze then
      let s ← saveState
      try
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.freeze_bv_val_iff rfl rfl))
        focus (evalStep (← `(tactic| (try simp [simp_step, -RegisterValue.bv.injEq]); (try rfl); done)))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else return false
  | .term nm =>
    if nm == ``AST.Terminator.ret then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.ret_top_leaf_iff rfl rfl rfl rfl (by llvm_step; rfl)) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.retVoid then
      let s ← saveState
      try
        evalStep (← `(tactic|
          refine $det:ident
            (Step.retVoid_top_iff rfl rfl rfl rfl) ?_))
        simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.br then
      let s ← saveState
      try
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.br_det_iff rfl rfl rfl))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.condBr then
      let s ← saveState
      try
        evalStep (← `(tactic| apply $det:ident))
        evalStep (← `(tactic| apply Step.condBr_val_det_iff rfl rfl rfl))
        evalStep (← `(tactic| ((try llvm_step); rfl)))
        solveFindBlock
        evalStep (← `(tactic| (simp only [splitPhis]; rfl)))
        solveEvalPhis 16; simpAfterStep; return true
      catch _ => restoreState s; return false
    else if nm == ``AST.Terminator.switch then
      let s ← saveState
      try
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
        solveEvalPhis 16; simpAfterStep; return true
      catch _ => restoreState s; return false
    else return false
  | _ => return false

/-- Try to finish a halted-vs-halted goal. -/
private def tryFinishHalted : TacticM Bool := do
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
      let gs ← getGoals
      let some hobj := gs.head? | throwError "tryFinishHalted: no goal"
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
      let gs ← getGoals
      let [hret, hmem] := gs | throwError "tryFinishHalted: unexpected goals"
      let close (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
        setGoals [g]
        withoutRecover <| Term.withoutErrToSorry <| (do tac; pure (← getGoals).isEmpty) <|> pure false
      let okV ← close hret (evalStep (← `(tactic|
        first
        | exact trivial
        | exact RegisterValue.IsRefinedBy.refl _)))
      unless okV do throwError "tryFinishHalted: values"
      let okM ← close hmem (do
        try evalStep (← `(tactic| simp (config := { decide := true }) only
          [deadOnReturnWrites_eq_nil_of_noPtr, deadOnReturnWrites_eq_nil, List.foldl_nil]))
        catch _ => pure ()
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
      if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn s!"{← IO.monoMsNow}   halted (refined writes) failed: {(← e.toMessageData.toString).take 400}"
        h.flush
      restoreState s2
    try
      evalStep (← `(tactic| apply Config.IsRefinedBy.of_halted))
      return true
    catch _ =>
      restoreState s2
      return false

/-- Evaluate value attributes (`applySingleAttrPure`) left in the goal once their value is
concrete enough: after an argument is split into `.poison`/`.value`, or a `range` condition is
decided. Only runs when the goal mentions `applySingleAttrPure` (the simp is not free on large
goals). -/
private def simpValueAttrs : TacticM Unit := do
  let hasAttr ← withMainContext do
    return ((← instantiateMVars (← getMainTarget)).find? (·.isConstOf ``applySingleAttrPure)).isSome
  if hasAttr then
    try evalStep (← `(tactic| simp only [applySingleAttrPure_noundef_bv_value,
      applySingleAttrPure_noundef_bv_poison, applySingleAttrPure_range_bv_value,
      applySingleAttrPure_range_bv_poison, except_bind_ok, except_bind_error])) catch _ => pure ()

/-- Try splitting a single `PoisonOr` hypothesis (used when symbolic `condBr`, `freeze`, or
    `evalDivRemUB` needs to inspect whether a symbolic operand is `.poison` or `.value`). -/
private def trySplitOnePoisonOr : TacticM Bool := do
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
      try
        evalStep (← `(tactic| rename_i $id:ident))
        gs := [gp] ++ (← getGoals)
      catch _ => pure ()
    let mut out : List MVarId := []
    for g in gs do
      setGoals [g]
      -- parameter attributes become evaluable once the argument is `.poison` or `.value`
      simpValueAttrs
      try evalStep (← `(tactic| llvm_simp)) catch _ => pure ()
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
private def trySplitOneBoolBv : TacticM Bool := do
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
    let s ← saveState
    try
      evalStep (← `(tactic|
        rcases bitvec1_eq_zero_or_one $id:ident with h_bv1_eq | h_bv1_eq <;> subst h_bv1_eq))
      let gs ← getGoals
      let mut out : List MVarId := []
      for g in gs do
        setGoals [g]
        try evalStep (← `(tactic| llvm_simp)) catch _ => pure ()
        simpAfterStep
        out := out ++ (← getGoals)
      setGoals out
      return true
    catch _ =>
      restoreState s
      return false
  return false

/-- The value a `condBr` on side `source` (or the target) branches on, as computed by the step
    lemma's own operand evaluation. Returns it only when it is symbolic (mentions free variables),
    i.e. when the branch cannot be decided. -/
private def condBrValue? (source : Bool) (side : ForallSide := {}) : TacticM (Option Expr) := do
  let det := mkIdent side.detStep
  let g0 ← getMainGoal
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
      let some b := (rhs.find? (·.isAppOfArity ``PoisonOr.value 2)).map (·.appArg!)
        | pure none
      g0.withContext do
        if ← isDefEq (← inferType b) (mkApp (mkConst ``BitVec) (mkNatLit 1)) then pure (some b)
        else pure none
    catch _ => pure none
  restoreState s
  match r with
  | some e => return if e.hasFVar && !e.hasMVar then some e else none
  | none => return none

/-- Case-split the goal on a symbolic `BitVec 1` value `e` (`e = 0#1 ∨ e = 1#1`), rewriting `e` in
the goal so the step that depends on it can evaluate, and keeping the case as a named hypothesis. -/
private def splitOnBit1 (e : Expr) : TacticM Bool := do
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
      try evalStep (← `(tactic|
        simp only [bitvec_ofBool_eq_zero, bitvec_ofBool_eq_one, bne_eq_false_iff_eq, bne_iff_ne,
          beq_eq_false_iff_ne, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff,
          Bool.or_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
          decide_eq_false_iff_not] at $hId:ident)) catch _ => pure ()
      -- Prune immediately if the new branch condition contradicts an earlier one.
      let sContra ← saveState
      let closedByContra ← try
          evalStep (← `(tactic| contradiction))
          pure (← getGoals).isEmpty
        catch _ =>
          restoreState sContra
          pure false
      if closedByContra then continue
      -- Drop the new hypothesis if an earlier one already states the same fact.
      try
        let g ← getMainGoal
        let dup ← g.withContext do
          let lctx ← getLCtx
          let some d := lctx.findFromUserName? nm | return false
          lctx.anyM fun d' => do
            if d'.fvarId == d.fvarId || d'.isImplementationDetail then return false
            withReducible (isDefEq d'.type d.type)
        if dup then evalStep (← `(tactic| clear $hId:ident))
      catch _ => pure ()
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
private def trySplitBranchValue (actX actY : NextAction) (side : ForallSide := {}) : TacticM Bool := do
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
private def switchValue? (source : Bool) (side : ForallSide := {}) :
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
      let some hcond := hcond? | throwError "switchValue?: no condition premise"
      let hcondTy ← instantiateMVars (← hcond.getType)
      setGoals [hcond]
      evalStep (← `(tactic|
        first
        | rfl
        | ((try llvm_step); exact ⟨rfl, HEq.rfl⟩)))
      let rhs := (← instantiateMVars hcondTy).appArg!
      let some b := (rhs.find? (·.isAppOfArity ``PoisonOr.value 2)).map (·.appArg!) | pure none
      let w? ← hcond.withContext do
        let bTy ← whnfR (← inferType b)
        let wE ← whnf (bTy.getArg! 0)
        pure wE.rawNatLit?
      let some w := w? | pure none
      pure (some (b, w))
    catch e =>
      if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn s!"{← IO.monoMsNow}   switchValue? failed: {(← e.toMessageData.toString).take 3000}"
        h.flush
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
      if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn s!"{← IO.monoMsNow}   switch cases failed: {(← e.toMessageData.toString).take 300}"
        h.flush
      return none
  let some cases := cases? | return none
  return some (b, w, cases)

/-- Split a goal on the symbolic scrutinee `b : BitVec w` of a `switch` against its case values:
`b = c₁` (substituted), `b ≠ c₁ ∧ b = c₂`, ..., and the default with every `b ≠ cᵢ` kept as a
hypothesis (`h_sw*`, which the `switch` step uses to pick the default). -/
private def trySplitSwitch (actX actY : NextAction) : TacticM Bool := do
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
  let s ← saveState
  try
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
        try evalStep (← `(tactic| simp [bitvec_ofInt_ofNat, bitvec_ofInt_negSucc] at $hn:ident))
        catch _ => pure ()
        pure (gp, (← getMainGoal))
      setGoals [posG]
      simpAfterStep
      out := out ++ (← getGoals)
      pending := negG
    out := out ++ [pending]
    setGoals out
    return true
  catch _ =>
    restoreState s
    return false

/-- Handle nondeterministic `freeze` on `.poison` (peeling target via `of_freeze_poison_right` first,
    then matching source via `freeze_bv_poison_step`). -/
private def tryStepFreezePoison (actX actY : NextAction) (side : ForallSide := {}) : TacticM Bool := do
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

/-- Weak head normal form of a term and, recursively, of the arguments of the constructors it
reaches whose types are the interpreter's structures (configurations, frames, lists, register
maps, values, `PoisonOr`, options, pairs). Terms of other types (bit vectors, numbers, the
program's AST, memory states) are left as they are: their form is the one later steps' lemmas and
`simp` expect, and normalizing them would only rebuild them. Without this, an interpreter
successor's fields stay unevaluated and every later step re-evaluates them. -/
private def deepWhnfSpine (e : Expr) : Nat → MetaM Expr
  | 0 => return e
  | depth + 1 => do
    let spine : Name → Bool := fun n =>
      n == ``Semantics.Config || n == ``MachineState || n == ``CallFrame || n == ``List || n == ``Prod ||
        n == ``Option || n == ``AssocMap || n == ``RegisterValue || n == ``PoisonOr ||
        n == ``Except
    let ty ← whnfR (← inferType e)
    if !(ty.getAppFn.constName?.map spine).getD false then return e
    let e ← whnf e
    let f := e.getAppFn
    let some cn := f.constName? | return e
    let some (.ctorInfo ci) := (← getEnv).find? cn | return e
    let args := e.getAppArgs
    let mut out := args
    for i in [ci.numParams:args.size] do
      out := out.set! i (← deepWhnfSpine args[i]! depth)
    return mkAppN f out

/-- Whether the interpreter fallback took a step in the current `llvm_symexec` (only such runs
can leave a goal outside the goal list; see the safety net at the end of `llvm_symexec`). -/
initialize execFallbackUsed : IO.Ref Bool ← IO.mkRef false

/-- Make a successor computed by the interpreter visible: replace `(execStep default c).2.1` in
the goal by its weak head normal form (a `Config` constructor; its fields stay as they are). -/
private def revealExecSuccessor : TacticM Unit := do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  -- `(execStep o c).2.1`, with the projections as functions or as primitive projections
  let isExec (x : Expr) : Bool := x.isAppOf `LeanNanoLlvm.Semantics.execStep
  let snd? : Expr → Option Expr
    | .proj ``Prod 1 x => some x
    | x => if x.isAppOfArity ``Prod.snd 3 then some (x.getArg! 2) else none
  let isSucc (e : Expr) : Bool :=
    match e with
    | .proj ``Prod 0 y => ((snd? y).map isExec).getD false
    | _ => e.isAppOfArity ``Prod.fst 3 && (((snd? (e.getArg! 2)).map isExec).getD false)
  if (ty.find? isSucc).isNone then throwError "revealExecSuccessor: no successor in the goal"
  -- every successor (both sides', after a step with an event on both)
  let mut ty := ty
  for _ in [0:4] do
    let some e := ty.find? isSucc | break
    let e' ← g.withContext <| withTransparency .default <| deepWhnfSpine e 64
    -- the successor must be a configuration (a step on a configuration with an unresolved
    -- choice, e.g. an `ite` on a symbolic condition, does not evaluate: the caller falls back);
    -- an `ite` of configurations is split by the loop next
    -- a `match` on what an external call returns (checked against its type and return
    -- attributes) is split by the loop next (`trySplitExtResult`)
    let env ← getEnv
    let isMatch := (match e'.getAppFn.constName? with
      | some n => Lean.Meta.isMatcherCore env n
      | none => false) &&
      (e'.find? fun x => x.isAppOfArity ``Semantics.ExtEnv.result 2).isSome
    unless isMatch || [``Semantics.Config.running, ``Semantics.Config.halted, ``Semantics.Config.ub,
        ``Semantics.Config.resourceError, ``Semantics.Config.staticError, ``ite, ``dite].any
        e'.isAppOf do
      let desc ← g.withContext <| match e' with
        | .proj _ _ x => do
          let y := match x with
            | .proj _ _ y => y
            | y => if y.isAppOfArity ``Prod.snd 3 then y.getArg! 2 else y
          let inner ← whnfD y
          -- the discriminant (the matcher's first argument after the motive) and its arguments
          let d := inner.getAppArgs.getD 1 inner
          let args ← (d.getAppArgs.toList.drop 2).mapM fun a => do pure ((← ppExpr a).pretty.take 300)
          pure s!"inner {inner.getAppFn.constName?}, discriminant {d.getAppFn.constName?} with {args}"
        | _ => pure s!"head {e'.getAppFn.constName?}"
      throwError "revealExecSuccessor: the successor does not evaluate ({desc})"
    ty := ty.replace fun x => if x == e then some e' else none
  let g' ← g.replaceTargetDefEq ty
  replaceMainGoal [g']

/-- Close a goal `∀ ys, lhs = rhs` (or `lhs = rhs`) by reflexivity checked by the kernel only:
the statement, closed over the local variables it mentions, becomes an auxiliary theorem whose
proof is `fun xs ys => rfl`. The kernel evaluates the interpreter far faster than the
elaborator's `whnf`; a failed check throws (so the caller can fall back). -/
private def closeByKernelRfl (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let pf ← forallTelescope ty fun ys body => do
    let body ← whnfR body
    unless body.isAppOfArity ``Eq 3 do throwError "closeByKernelRfl: not an equation"
    mkLambdaFVars ys (← mkEqRefl (body.getArg! 1))
  let fvs := (collectFVars {} ty).fvarIds
  let lctx ← getLCtx
  let xs := (lctx.getFVarIds.filter fvs.contains).map mkFVar
  let thmTy ← mkForallFVars xs ty
  let thmPf ← mkLambdaFVars xs pf
  let thm ← withOptions (fun o => o.setBool `Elab.async false) do
    mkAuxLemma [] thmTy thmPf (cache := false)
  g.assign (mkAppN (mkConst thm) xs)

/-- Close `(execStep o c).1 = none` when evaluating the step is stuck (on symbolic memory, ...):
the next instruction cannot emit an event (`execStep_event_none`, its premise decided by the
kernel). `false` if the goal has another shape or the instruction may emit. -/
private def closeSilentStep (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 2).isAppOf ``Option.none do return false
  let lhs := ty.getArg! 1
  -- `(execStep o c).1`, as a function or a primitive projection
  let ex? : Option Expr := match lhs with
    | .proj ``Prod 0 x => some x
    | x => if x.isAppOfArity ``Prod.fst 3 then some (x.getArg! 2) else none
  let some ex := ex? | return false
  unless ex.isAppOfArity `LeanNanoLlvm.Semantics.execStep 2 do return false
  let c := ex.getArg! 1
  let prem ← mkEq (mkApp (mkConst `LeanNanoLlvm.Semantics.Config.nextMayEmitB) c) (mkConst ``Bool.false)
  let s ← saveState
  try
    let hp ← mkFreshExprMVar prem
    closeByKernelRfl hp.mvarId!
    g.assign (← mkExpectedTypeHint
      (mkApp3 (mkConst `LeanNanoLlvm.Semantics.execStep_event_none) (ex.getArg! 0) c hp) ty)
    return true
  catch _ =>
    restoreState s
    return false

/-- Close `(execStep o c).1 = some e` when the event `c` emits is `e` only up to arithmetic
identities: evaluate it (`whnf`, default transparency), then prove the two events equal by
simplification. -/
private def closeEventEq (g : MVarId) : TacticM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  unless ty.isAppOfArity ``Eq 3 do throwError "closeEventEq: not an equation"
  let lhs := ty.getArg! 1
  let rhs := ty.getArg! 2
  let ev ← withTransparency .default <| whnf lhs
  unless ev.isAppOfArity ``Option.some 2 do throwError "closeEventEq: the target emits no event"
  let ev ← normEvent ev
  -- `lhs = ev` definitionally (checked with the proof); `ev = rhs` by simplification
  let eqTy ← mkEq ev rhs
  let h ← mkFreshExprSyntheticOpaqueMVar eqTy
  let saved ← getGoals
  setGoals [h.mvarId!]
  evalTactic (← `(tactic| simp [simp_llvm, BitVec.sub_sdiv_mul_eq_srem, BitVec.sub_udiv_mul_eq_umod]))
  let rest ← getGoals
  unless rest.isEmpty do
    setGoals rest
    evalTactic (← `(tactic| rfl))
  setGoals saved
  g.assign (← mkExpectedTypeHint h ty)

/-- The generic step by the interpreter (`LeanNanoLlvm.Refinement.ExecStep`), when the
instruction-specific lemmas do not apply: the source of a refinement (`left`), its target, or the
configuration of an `Avoids` goal (`avoid`). -/
private def stepByExec (which : String) : TacticM Bool := do
  if (← IO.getEnv "LNL_SYMEXEC_NO_EXEC").isSome then return false
  let g0 ← getMainGoal
  let s ← saveState
  -- without error recovery: a failed elaboration must throw (and fall back), not log and `sorry`
  let ok ← withoutRecover <| Term.withoutErrToSorry <| withOptions (fun o => o.setBool `llvm.inStep true) <| try
    -- the side conditions are left as goals and closed by the kernel
    match which with
    | "left" =>
      let l := mkIdent `LeanNanoLlvm.Refinement.Config.IsRefinedBy.of_exec_left
      evalStep (← `(tactic| refine $l:ident (by first | assumption | exact hwfMem) ?_ ?_))
    | "right" =>
      let l := mkIdent `LeanNanoLlvm.Refinement.Config.IsRefinedBy.of_exec_right
      evalStep (← `(tactic| refine $l:ident ?_ ?_ ?_ ?_))
    | "event" =>
      -- the event, read off the source's step; the lemma instantiated with it, then applied
      let g ← getMainGoal
      let gs ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        let cX := ty.getArg! 1
        let dflt ← mkAppOptM ``Inhabited.default #[some (mkConst ``LeanNanoLlvm.OracleState), none]
        let ex ← mkAppM `LeanNanoLlvm.Semantics.execStep #[dflt, cX]
        let ev ← withTransparency .default <| whnf (← mkAppM ``Prod.fst #[ex])
        unless ev.isAppOfArity ``Option.some 2 do throwError m!"stepByExec: the source emits no event: {ev}"
        -- any event: the objects it exposes join the caller's for the rest (`…_escape`)
        let lem ← mkConstWithFreshMVarLevels
          `LeanNanoLlvm.Refinement.Config.IsRefinedBy.of_exec_event_both_escape
        let gs ← g.apply lem
        -- the goals: hwf, hevX (`… = some ?e`), hcf, hdet, hevY, the continuation
        let hwf := gs.head!
        try hwf.assumption
        catch _ =>
          let some d := (← getLCtx).findFromUserName? `hwfMem | throwError "stepByExec: no hwfMem"
          hwf.assign d.toExpr
        let hevX := gs[1]!
        let hevTy ← instantiateMVars (← hevX.getType)
        let rhs := hevTy.getArg! 2
        unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isMVar do
          throwError "stepByExec: unexpected event goal"
        rhs.appArg!.mvarId!.assign (← normEvent ev.appArg!)
        pure gs.tail
      setGoals gs
    | "event-refined" =>
      -- both sides emit events that differ, the source's refined by the target's (a frozen
      -- value passed where the source passes `poison`, ...)
      let g ← getMainGoal
      let gs ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        let cX := ty.getArg! 1
        let cY := ty.getArg! 2
        let dflt ← mkAppOptM ``Inhabited.default #[some (mkConst ``LeanNanoLlvm.OracleState), none]
        let evX ← withTransparency .default <| whnf (← mkAppM ``Prod.fst
          #[← mkAppM `LeanNanoLlvm.Semantics.execStep #[dflt, cX]])
        let evY ← withTransparency .default <| whnf (← mkAppM ``Prod.fst
          #[← mkAppM `LeanNanoLlvm.Semantics.execStep #[dflt, cY]])
        unless evX.isAppOfArity ``Option.some 2 && evY.isAppOfArity ``Option.some 2 do
          throwError "stepByExec: not both sides emit an event"
        let lem ← mkConstWithFreshMVarLevels
          `LeanNanoLlvm.Refinement.Config.IsRefinedBy.of_exec_event_refined
        let gs ← g.apply lem
        -- the goals: hwf, hevX, hcf, hdet, hevY, he, the continuation
        let hwf := gs.head!
        try hwf.assumption
        catch _ =>
          let some d := (← getLCtx).findFromUserName? `hwfMem | throwError "stepByExec: no hwfMem"
          hwf.assign d.toExpr
        for (i, ev) in [(1, evX), (4, evY)] do
          let hTy ← instantiateMVars (← gs[i]!.getType)
          let rhs := hTy.getArg! 2
          unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isMVar do
            throwError "stepByExec: unexpected event goal"
          rhs.appArg!.mvarId!.assign (← normEvent ev.appArg!)
        -- the events' refinement, by simplification
        let he := gs[5]!
        setGoals [he]
        evalStep (← `(tactic| intro _ _))
        let sEv ← saveState
        try
          evalStep (← `(tactic| exact TraceEvent.IsRefinedBy.refl _))
        catch _ =>
          restoreState sEv
          evalStep (← `(tactic| simp [TraceEvent.IsRefinedBy, RegisterValue.IsRefinedByList,
            RegisterValue.IsRefinedBy, SeenIsRefinedBy, SeenObjsIsRefinedBy, ViewsIsRefinedBy, OptViewIsRefinedBy, PoisonOr.IsRefinedBy, MachineState.extSeen,
            RegisterValue.ptrIdsList, RegisterValue.ptrIds]))
        unless (← getGoals).isEmpty do
          throwError "stepByExec: the events are not refined: {← (← getGoals).mapM fun g => g.withContext do pure ((← ppExpr (← instantiateMVars (← g.getType))).pretty.take 1500)}"
        pure [gs[1]!, gs[2]!, gs[3]!, gs[4]!, gs[6]!]
      setGoals gs
    | "avoid-event" =>
      -- an event against the target's next one: the continuation assumes they match
      let g ← getMainGoal
      let gs ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        let cX := ty.getArg! 1
        let dflt ← mkAppOptM ``Inhabited.default #[some (mkConst ``LeanNanoLlvm.OracleState), none]
        let ex ← mkAppM `LeanNanoLlvm.Semantics.execStep #[dflt, cX]
        let ev ← withTransparency .default <| whnf (← mkAppM ``Prod.fst #[ex])
        unless ev.isAppOfArity ``Option.some 2 do throwError "stepByExec: the source emits no event"
        let lem ← mkConstWithFreshMVarLevels `LeanNanoLlvm.Refinement.Config.Avoids.of_exec_event_det
        let gs ← g.apply lem
        -- the goals: hcf, hdet, hev (`… = some ?e`), the continuation
        let hev := gs[2]!
        let hevTy ← instantiateMVars (← hev.getType)
        let rhs := hevTy.getArg! 2
        unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isMVar do
          throwError "stepByExec: unexpected event goal"
        rhs.appArg!.mvarId!.assign (← normEvent ev.appArg!)
        pure gs
      setGoals gs
    | _ =>
      let l := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_exec_det
      evalStep (← `(tactic| refine $l:ident ?_ ?_ ?_ ?_))
    let _ := g0
    if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then
      IO.eprintln s!"stepByExec {which}: goals {← (← getGoals).mapM fun g => g.getTag}"
    -- the side conditions come first, in order; the continuation is the last goal
    let n := if which == "left" then 1
      else if which == "event" || which == "event-refined" then 4 else 3
    let gs ← getGoals
    if gs.length < n + 1 then throwError "stepByExec: unexpected goals"
    for (g, i) in (gs.take n).zipIdx do
      try closeByKernelRfl g
      catch e =>
        -- the target's event, when it is not definitionally the source's: computed, then shown
        -- equal by simplification (e.g. `a - sdiv a b * b` against `srem a b`)
        if which == "event" && i == 3 then closeEventEq g
        else if ← closeSilentStep g then pure ()
        else throw e
    setGoals (gs.drop n)
    revealExecSuccessor
    -- the source's successor is well formed (for its next interpreter step)
    if which == "left" || which == "event" || which == "event-refined" then
      let nm := (← getMainDecl).lctx.getUnusedName `hwf_exec
      evalStep (← `(tactic| intro $(mkIdent nm):ident))
    -- the event matched the target's: what that says of the choices so far
    if which == "avoid-event" then
      let nm := mkIdent ((← getMainDecl).lctx.getUnusedName `h_ev_match)
      evalStep (← `(tactic| intro $nm:ident))
      evalStep (← `(tactic| obtain ⟨_, _, $nm:ident⟩ := $nm:ident))
      try evalStep (← `(tactic| simp [TraceEvent.IsRefinedBy, RegisterValue.IsRefinedByList,
        RegisterValue.IsRefinedBy, SeenIsRefinedBy, SeenObjsIsRefinedBy, ViewsIsRefinedBy, OptViewIsRefinedBy] at $nm:ident))
      catch _ => pure ()
    simpAfterStep
    execFallbackUsed.set true
    if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then IO.eprintln s!"stepByExec {which}: ok"
    return true
  catch e =>
    if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then
      IO.eprintln s!"stepByExec {which}: failed {(← e.toMessageData.toString).take 150}"
    if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"{← IO.monoMsNow}   stepByExec {which} failed: {(← e.toMessageData.toString).take 1500}"
      h.flush
    restoreState s
    return false
  if ok then
    recordStep g0 (← getGoals) s!"llvm_exec_step {repr which}"
  return ok

/-- `llvm_exec_step "left"|"right"|"event"|"event-refined"|"avoid-event"|"avoid"`:
    take one generic interpreter step (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_exec_step " which:str : tactic => do
  unless ← stepByExec which.getString do
    throwError "llvm_exec_step {which.getString}: failed"

/-- Case-split on the condition of an `ite` in the goal (a symbolic choice the step lemmas left). -/
private def trySplitIte : TacticM Bool := do
  let sSplit ← saveState
  -- a condition an earlier split decided: rewrite with that split's hypothesis instead of
  -- splitting again
  let decided ← withMainContext do
    let lctx ← getLCtx
    return lctx.foldl (init := #[]) fun acc d =>
      if !d.isImplementationDetail && (d.userName.toString.startsWith "h_ite_sym") then
        acc.push d.userName else acc
  unless decided.isEmpty do
    let before ← instantiateMVars (← getMainTarget)
    let ids := decided.map mkIdent
    try
      evalStep (← `(tactic| simp only [$[$ids:ident],*, ↓reduceIte, not_false_eq_true]))
      if (← getGoals).isEmpty then return true
      if (← instantiateMVars (← getMainTarget)) != before then return true
    catch _ => restoreState sSplit
  try
    let cond? ← withMainContext do
      let tgt ← instantiateMVars (← getMainTarget)
      -- a condition not literally decided and not decided by an earlier split's hypothesis
      let lctx ← getLCtx
      let known : Array Expr := lctx.foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail then acc else acc.push d.type
      let decided (c : Expr) : Bool :=
        c.isConstOf ``True || c.isConstOf ``False ||
          known.any fun t => t == c || (t.isAppOfArity ``Not 1 && t.appArg! == c)
      let found := tgt.find? fun e =>
        e.isAppOf ``ite && e.getAppArgs.size ≥ 5 && !decided (e.getArg! 1)
      match found with
      | some e => return some e.getAppArgs[1]!
      | none => return none
    if let some condExpr := cond? then
      -- a condition with a trivial part (`c ∧ False`, the conjunct of an absent flag): simplified
      if (condExpr.find? fun x => x.isConstOf ``False || x.isConstOf ``True).isSome then
        let before ← instantiateMVars (← getMainTarget)
        try
          evalStep (← `(tactic| simp only [and_false, false_and, and_true, true_and, or_false,
            false_or, ↓reduceIte]))
          if (← getGoals).isEmpty then return true
          if (← instantiateMVars (← getMainTarget)) != before then return true
        catch _ => restoreState sSplit
      -- a closed condition (`True ∧ True`, `(255#8 == 0#8) = true`, ...): decided, not split
      if !condExpr.hasFVar && !condExpr.hasMVar then
        let before ← instantiateMVars (← getMainTarget)
        try
          evalStep (← `(tactic| simp (config := { decide := true }) only [↓reduceIte, and_self,
            and_true, true_and, Bool.and_self, Bool.and_true, Bool.true_and]))
          if (← getGoals).isEmpty then return true
          if (← instantiateMVars (← getMainTarget)) != before then return true
        catch _ => restoreState sSplit
      if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn s!"{← IO.monoMsNow}   split ite on {← withMainContext do pure ((← ppExpr condExpr).pretty.take 200)}"
        h.flush
      let hNm := (← getMainDecl).lctx.getUnusedName `h_ite_sym
      let hName := mkIdent hNm
      -- split on the condition itself (not its pretty-printed syntax, which may not elaborate
      -- back: structure literals, ...)
      let g0 ← getMainGoal
      let (bp, bn) ← g0.byCases condExpr hNm
      recordStep g0 [bp.mvarId, bn.mvarId] s!"by_cases {hNm} : {← g0.withContext (ppExpr condExpr)}"
      setGoals [bp.mvarId, bn.mvarId]
      let gs ← getGoals
      let mut out : List MVarId := []
      for sg in gs do
        setGoals [sg]
        -- a branch whose condition is contradictory (`c ∧ False`, ...) closes
        try evalStep (← `(tactic| simp only [and_false, false_and, not_true_eq_false] at $hName:ident))
        catch _ => pure ()
        if (← getGoals).isEmpty then continue
        try evalStep (← `(tactic| simp only [$hName:ident, ↓reduceIte, not_false_eq_true])) catch _ => pure ()
        simpValueAttrs
        simpAfterStep
        out := out ++ (← getGoals)
      setGoals out
      return true
    else
      return false
  catch _ =>
    restoreState sSplit
    return false

/-- A configuration the O(1) inspection does not recognize (e.g. a `match` on a return attribute's
check of a concrete value): evaluate it (default transparency, its structure only) and use the
result if it is a configuration or an `ite` of them. `idx` is its argument position in the goal. -/
private def revealConfigArg (idx : Nat) : TacticM Bool := do
  if (← IO.getEnv "LNL_SYMEXEC_NO_REVEAL").isSome then return false
  let s ← saveState
  try
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    let c := ty.getArg! idx
    -- a choice between configurations is the `ite` split's
    if c.isAppOf ``ite || c.isAppOf ``dite then throwError "revealConfigArg: an ite"
    let c' ← g.withContext <| withTransparency .default <| deepWhnfSpine c 64
    unless [``Semantics.Config.running, ``Semantics.Config.halted, ``Semantics.Config.ub,
        ``Semantics.Config.resourceError, ``Semantics.Config.staticError].any
        c'.isAppOf do throwError "revealConfigArg: no configuration"
    if c' == c then throwError "revealConfigArg: no progress"
    let args := ty.getAppArgs.set! idx c'
    let g' ← g.replaceTargetDefEq (mkAppN ty.getAppFn args)
    recordStep g [g'] s!"llvm_reveal_config {idx}"
    replaceMainGoal [g']
    return true
  catch _ =>
    restoreState s
    return false

/-- `llvm_reveal_config idx`: evaluate the `idx`-th configuration argument of the goal to a
    constructor (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_reveal_config " idx:num : tactic => do
  unless ← revealConfigArg idx.getNat do
    throwError "llvm_reveal_config {idx.getNat}: failed"

/-- The `Avoids` side (`LeanNanoLlvm.Refinement.Disprove.Avoids`, named here without importing it). -/
private def avoidsSide : ForallSide :=
  { detStep := `LeanNanoLlvm.Refinement.Config.Avoids.of_det_step
    freezePoison := `LeanNanoLlvm.Refinement.Config.Avoids.of_freeze_poison }

/-- One step on a refutation goal `Config.Avoids ids c trY vY memY`: step `c` for every successor
(its universally quantified choices become variables), split on a symbolic branch or poison, or,
at a halted `c`, leave the statement that its value does not match (bit vectors in the choice
variables). -/
private def stepAvoids (act : NextAction) : TacticM Bool := do
  match act with
  | .halted =>
    let s ← saveState
    try
      let ofHaltedAborts := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_halted_aborts
      let ofHalted := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_halted
      let nrb := mkIdent `LeanNanoLlvm.Refinement.notRefinesB_bv_value
      let nrbp := mkIdent `LeanNanoLlvm.Refinement.notRefinesB_bv_value_poison
      evalStep (← `(tactic| first | exact $ofHaltedAborts:ident | apply $ofHalted:ident))
      try evalStep (← `(tactic| simp only [$nrb:ident, $nrbp:ident, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq])) catch _ => pure ()
      return true
    catch _ => restoreState s; return false
  | .ub => return false
  | .unknown => revealConfigArg 1
  | _ =>
    if ← stepTargetAction act avoidsSide then return true
    if ← tryStepFreezePoison .halted act avoidsSide then return true
    if ← trySplitBranchValue .halted act avoidsSide then return true
    if (match act with | .instr _ | .term _ => true | _ => false) then
      if ← stepByExec "avoid" then return true
      if ← stepByExec "avoid-event" then return true
    if ← trySplitOnePoisonOr then return true
    if ← trySplitOneBoolBv then return true
    trySplitIte

/-- A stuck step that depends on a symbolic `i1` value already computed (e.g. `llvm.assume` of a
comparison): split on the first such value stored in the goal, `.bv 1 (.value b)` with `b`
mentioning variables, so the step can evaluate in each case. -/
private def trySplitStoredBit1 : TacticM Bool := do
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
private def splitExtResultCase : TacticM (List MVarId) := do
  -- its type check: a value of another form is replaced (by zero); one of this form
  -- whose width (or length) is another, too: split on the width and substitute it
  try evalStep (← `(tactic| simp only [RegisterValue.matchesType, beq_iff_eq, withSiteAttrs,
    Bool.false_eq_true, ↓reduceIte])) catch _ => pure ()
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
    try evalStep (← `(tactic| simp only [↓reduceIte])) catch _ => pure ()
    gs' := gs' ++ (← getGoals)
    setGoals [bcNeg.mvarId]
    try evalStep (← `(tactic| simp only [$hn:ident, ↓reduceIte, not_false_eq_true]))
    catch _ => pure ()
    gs' := gs' ++ (← getGoals)
    setGoals gs'
  let mut gs'' : List MVarId := []
  for g in ← getGoals do
    setGoals [g]
    try evalStep (← `(tactic| simp only [RegisterValue.nullOf, List.replicate])) catch _ => pure ()
    simpValueAttrs
    -- a `range` check of its bits: the bounds are ground terms
    try evalStep (← `(tactic| simp only [BitVec.reduceOfInt, BitVec.reduceNeg, BitVec.reduceToNat,
      Nat.reduceLeDiff, Nat.reduceLTLE, Nat.not_lt_zero, decide_false, Bool.or_false,
      Bool.and_false, ↓reduceIte, ge_iff_le])) catch _ => pure ()
    simpAfterStep
    gs'' := gs'' ++ (← getGoals)
  return gs''

/-- What an external call returns (`ExtEnv.result ext hist`, an arbitrary value: refinement
quantifies over the environment), once a check of it (its type, its return attributes) blocks
both sides: generalize it (every occurrence, so both sides keep the same value) and split it by
its form, so the checks evaluate (into `if`s on its bits, split next). -/
private def trySplitExtResult : TacticM Bool := do
  let g0 ← getMainGoal
  let s ← saveState
  let ok ← withOptions (fun o => o.setBool `llvm.inStep true) <| try
    let g ← getMainGoal
    let some e ← g.withContext do
        let tgt ← instantiateMVars (← g.getType)
        return tgt.find? fun e => e.isAppOfArity ``Semantics.ExtEnv.result 2 && !e.hasLooseBVars
      | return false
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
        if !f.isFVar then continue
        let g ← getMainGoal
        let ty ← g.withContext do instantiateMVars (← inferType f)
        if ty.isAppOf ``PoisonOr || ty.isAppOf ``IntW || ty.isAppOf ``FloatW then
          let nmV := (← g.getDecl).lctx.getUnusedName `r_ext_v
          let g ← g.rename f.fvarId! nmV
          setGoals [g]
          let id := mkIdent nmV
          evalStep (← `(tactic| cases $id:ident using PoisonOr.casesOn'))
          break
      for gF in ← getGoals do
        setGoals [gF]
        out := out ++ (← splitExtResultCase)
    setGoals out
    return true
  catch _ =>
    restoreState s
    return false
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
private def trySubstClosedEqs : TacticM Bool := do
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
  let s ← saveState
  try
    let mut g := g
    for h in hs do
      let nm ← g.withContext do return (← h.getDecl).userName
      let gNext ← Lean.Meta.subst g h
      recordStep g [gNext] s!"subst {nm}"
      g := gNext
    replaceMainGoal [g]
    simpAfterStep
    return true
  catch _ =>
    restoreState s
    return false

/-- The last resorts when no step lemma and no split applies: the generic interpreter step on the
source, then on the target; failing both, split a symbolic value into poison or a value, which may
let the interpreter step evaluate next time. -/
private def stepLastResort (actX actY : NextAction) : TacticM Bool := do
  let isStep : NextAction → Bool := fun | .instr _ | .term _ => true | _ => false
  -- a configuration the inspection does not recognize: evaluate the value attributes it applies
  -- (e.g. a return attribute's check of a concrete value)
  let isUnknown : NextAction → Bool := fun | .unknown => true | _ => false
  if isUnknown actX || isUnknown actY then
    let before ← instantiateMVars (← getMainTarget)
    simpValueAttrs
    if !(← getGoals).isEmpty then
      if (← instantiateMVars (← getMainTarget)) != before then return true
    else return true
    if ← trySplitExtResult then return true
  if ← trySubstClosedEqs then return true
  let isAlloca : NextAction → Bool
    | .instr nm => nm == ``AST.Instruction.alloca
    | _ => false
  let canEmitEvent : NextAction → Bool
    | .instr nm => nm == ``AST.Instruction.call || nm == ``AST.Instruction.load ||
        nm == ``AST.Instruction.store
    | _ => false
  -- When both sides are calls, try event matching before silent-step fallbacks so external calls
  -- don't waste two failing kernel checks (`left` and `right`) on every call.
  let bothCalls := match actX, actY with
    | .instr nX, .instr nY => nX == ``AST.Instruction.call && nY == ``AST.Instruction.call
    | _, _ => false
  if bothCalls then
    if ← stepByExec "event" then return true
    if ← stepByExec "event-refined" then return true
  if isStep actX && !isAlloca actX && (← stepByExec "left") then return true
  if isStep actY && !isAlloca actY then
    if ← stepByExec "right" then
      if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then
        IO.eprintln s!"lastResort: right ok, goals {← (← getGoals).mapM (·.getTag)}"
      return true
  -- both sides emit an event (e.g. volatile load/store, or a call not handled above)
  if !bothCalls && canEmitEvent actX && canEmitEvent actY && (← stepByExec "event") then return true
  if !bothCalls && canEmitEvent actX && canEmitEvent actY && (← stepByExec "event-refined") then return true
  if isStep actX || isStep actY then
    if ← trySplitOnePoisonOr then return true
    if ← trySplitStoredBit1 then return true
    -- a value stored as an `if` (a `getelementptr`'s overflow checks, ...) that the step needs
    return ← trySplitIte
  return false

/-- Evaluate the closed data layout and configuration of a refinement environment
(`(RefinementEnv.ofTopLevel m cfg).dl`, ...) in a goal to literals once: steps that depend on them
(a `getelementptr`'s index width, ...) then evaluate by simplification. -/
private def normalizeEnvFields : TacticM Unit := do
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
      if ty' == ty then return g
      let g' ← g.replaceTargetDefEq ty'
      recordStep g [g'] "llvm_norm_env"
      return g'
    out := out ++ [g']
  setGoals out

/-- `llvm_norm_env`: evaluate closed `RefinementEnv.dl` / `RefinementEnv.cfg` projections
    in the goal (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_norm_env" : tactic => normalizeEnvFields

/-- Fuel-bounded symbolic execution loop on all open `Config.IsRefinedBy` goals. -/
private def symexecLoop (fuel : Nat) : TacticM Unit := do
  match fuel with
  | 0 => return ()
  | fuel + 1 =>
    let goals ← getGoals
    if goals.isEmpty then return ()
    if (← IO.getEnv "LNL_SYMEXEC_DEBUG").isSome then
      IO.eprintln s!"loop goals: {← goals.mapM fun g => do return s!"{← g.getTag}{if ← g.isAssigned then "*" else ""}"}"
    let mut anyProgress := false
    let mut remaining : List MVarId := []
    for g in goals do
      -- a goal can be solved as a side effect of solving another (shared metavariables)
      if ← g.isAssigned then continue
      setGoals [g]
      let tgt ← instantiateMVars (← getMainTarget)
      if tgt.isAppOf ``Config.IsRefinedBy && tgt.getAppArgs.size ≥ 3 then
        let cX := tgt.getAppArgs[1]!
        let cY := tgt.getAppArgs[2]!
        let (actX, actY) ← withMainContext do
          return (← inspectConfig cX, ← inspectConfig cY)
        -- a log appended as it happens (`LNL_SYMEXEC_LOG`; messages are only shown when the
        -- command ends, so they are lost when a run is cut short)
        if let some f ← IO.getEnv "LNL_SYMEXEC_LOG" then
          let desc : NextAction → String
            | .ub => "ub" | .halted => "halted" | .instr n => s!"instr {n.componentsRev.headD .anonymous}"
            | .term n => s!"term {n.componentsRev.headD .anonymous}" | .unknown => "unknown"
          let h ← IO.FS.Handle.mk f .append
          h.putStrLn s!"{← IO.monoMsNow} {← g.getTag}: {desc actX} / {desc actY}"; h.flush
        match actX, actY with
        | .halted, .halted =>
          if ← tryFinishHalted then
            anyProgress := true
            remaining := remaining ++ (← getGoals)
          else
            remaining := remaining ++ [g]
        | _, _ =>
          let p1 ← stepSourceAction actX
          if p1 then
            anyProgress := true
            remaining := remaining ++ (← getGoals)
          else
            let p2 ← stepTargetAction actY
            if p2 then
              anyProgress := true
              remaining := remaining ++ (← getGoals)
            else
              -- Try nondeterministic `freeze` on `.poison`
              let p3 ← tryStepFreezePoison actX actY
              if p3 then
                anyProgress := true
                remaining := remaining ++ (← getGoals)
              else
                -- Try simplifying / splitting when stuck on symbolic `condBr`, `switch`, `freeze`, or `div`/`rem`
                -- no step applies: splitting a symbolic value (a branch condition, poison or a
                -- value) may let a step lemma or the interpreter step evaluate
                let needsSplit := match actX, actY with
                  | .term ``AST.Terminator.condBr, _ => true
                  | _, .term ``AST.Terminator.condBr => true
                  | .term ``AST.Terminator.switch, _ => true
                  | _, .term ``AST.Terminator.switch => true
                  | .instr ``AST.Instruction.freeze, _ => true
                  | _, .instr ``AST.Instruction.freeze => true
                  | .unknown, _ => true
                  | _, .unknown => true
                  | _, _ => false
                let isUnk : NextAction → Bool := fun | .unknown => true | _ => false
                -- (`trySplitExtResult` runs only for an unknown side: a split here leaves its cases)
                let splitExt ← if isUnk actX || isUnk actY then trySplitExtResult else pure false
                if splitExt then
                  anyProgress := true
                  remaining := remaining ++ (← getGoals)
                else if needsSplit && (← trySplitBranchValue actX actY) then
                  anyProgress := true
                  remaining := remaining ++ (← getGoals)
                else if needsSplit && (← trySplitSwitch actX actY) then
                  anyProgress := true
                  remaining := remaining ++ (← getGoals)
                else if needsSplit then
                  let p4 ← trySplitOnePoisonOr
                  if p4 then
                    anyProgress := true
                    remaining := remaining ++ (← getGoals)
                  else
                    let p5 ← trySplitOneBoolBv
                    if p5 then
                      anyProgress := true
                      remaining := remaining ++ (← getGoals)
                    else
                      let p6 ← trySplitIte
                      if p6 then
                        anyProgress := true
                        remaining := remaining ++ (← getGoals)
                      else if ← stepLastResort actX actY then
                        anyProgress := true
                        remaining := remaining ++ (← getGoals)
                      else
                        remaining := remaining ++ [g]
                else if ← stepLastResort actX actY then
                  anyProgress := true
                  remaining := remaining ++ (← getGoals)
                else
                  remaining := remaining ++ [g]
      else if tgt.isAppOf `LeanNanoLlvm.Refinement.Config.Avoids && tgt.getAppArgs.size ≥ 3 then
        let act ← withMainContext (inspectConfig tgt.getAppArgs[1]!)
        if ← stepAvoids act then
          anyProgress := true
          remaining := remaining ++ (← getGoals)
        else
          remaining := remaining ++ [g]
      else
        remaining := remaining ++ [g]
    setGoals remaining
    if anyProgress then
      symexecLoop fuel

/-- `llvm_symexec` symbolically executes deterministic silent instructions and terminators on
    source and target using O(1) AST head dispatch, handles symbolic `condBr`/`switch` branching
    and nondeterministic `freeze`, closes `.ub` / `unreachable` / `condBr poison` / `switch poison`
    goals immediately, and reduces `.halted` vs `.halted` to `RegisterValue.IsRefinedBy .id retX retY`. -/
elab "llvm_symexec" : tactic => do
  let before := (← getMCtx).decls
  let outer ← execFallbackUsed.get
  execFallbackUsed.set false
  try normalizeEnvFields catch _ => pure ()
  symexecLoop 128
  let used ← execFallbackUsed.get
  execFallbackUsed.set (outer || used)
  -- A refinement goal created by the run that is neither solved nor among the goals (dropped by
  -- a step that replaced the goal list) is put back, so it is reported as an unsolved goal.
  let goals ← getGoals
  let mut lost : List MVarId := []
  if used then
    for (m, d) in (← getMCtx).decls do
      if before.contains m || goals.contains m then continue
      if !d.kind.isSyntheticOpaque then continue
      if (← m.isAssigned) || (← m.isDelayedAssigned) then continue
      if (← instantiateMVars d.type).isAppOf ``Config.IsRefinedBy then
        if (← IO.getEnv "LNL_SYMEXEC_LOST").isSome then IO.eprintln s!"LOST goal {d.userName}"
        lost := lost ++ [m]
  unless lost.isEmpty do setGoals (goals ++ lost)
  if (← IO.getEnv "LNL_SYMEXEC_STUCK").isSome then
    let desc : NextAction → String
      | .ub => "ub" | .halted => "halted" | .instr n => s!"instr {(n.componentsRev.headD .anonymous).toString}"
      | .term n => s!"term {(n.componentsRev.headD .anonymous).toString}" | .unknown => "unknown"
    for g in ← getGoals do
      let tgt ← instantiateMVars (← g.getType)
      if tgt.isAppOf ``Config.IsRefinedBy && tgt.getAppArgs.size ≥ 3 then
        let (a, b) ← g.withContext do
          return (← inspectConfig tgt.getAppArgs[1]!, ← inspectConfig tgt.getAppArgs[2]!)
        IO.eprintln s!"SYMEXEC-STUCK src={desc a} tgt={desc b}"

end Tactics

end LeanNanoLlvm.Refinement

