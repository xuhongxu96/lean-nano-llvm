import LeanNanoLlvm.Tactic.Symexec.Step

/-! # Symbolic Execution Fallback: Interpreter Stepping (`llvm_exec_step`), `ite` Splitting, and Config Reveal -/

namespace LeanNanoLlvm.Refinement

open LeanNanoLlvm
open Semantics

section Tactics

open Lean Meta Elab Tactic

/-- Weak head normal form of a term and, recursively, of the arguments of the constructors it
reaches whose types are the interpreter's structures (configurations, frames, lists, register
maps, values, `PoisonOr`, options, pairs). Terms of other types (bit vectors, numbers, the
program's AST, memory states) are left as they are: their form is the one later steps' lemmas and
`simp` expect, and normalizing them would only rebuild them. Without this, an interpreter
successor's fields stay unevaluated and every later step re-evaluates them. -/
def deepWhnfSpine (e : Expr) : Nat → MetaM Expr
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
def revealExecSuccessor : TacticM Unit := do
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
          let y := (snd? x).getD x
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
def closeByKernelRfl (g : MVarId) : MetaM Unit := g.withContext do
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
def closeSilentStep (g : MVarId) : MetaM Bool := g.withContext do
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
def closeEventEq (g : MVarId) : TacticM Unit := g.withContext do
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

/-- Solve an `hwf` subgoal by `assumption` or by the `hwfMem` local hypothesis. -/
def solveHwfMem (hwf : MVarId) : MetaM Unit := do
  try hwf.assumption
  catch _ =>
    let some d := (← getLCtx).findFromUserName? `hwfMem | throwError "stepByExec: no hwfMem"
    hwf.assign d.toExpr

/-- Assign the event metavariable on the RHS of an `… = some ?e` subgoal. -/
def assignEventGoal (hev : MVarId) (ev : Expr) : MetaM Unit := do
  let hevTy ← instantiateMVars (← hev.getType)
  let rhs := hevTy.getArg! 2
  unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isMVar do
    throwError "stepByExec: unexpected event goal"
  rhs.appArg!.mvarId!.assign (← normEvent ev.appArg!)

/-- The generic step by the interpreter (`LeanNanoLlvm.Refinement.ExecStep`), when the
instruction-specific lemmas do not apply: the source of a refinement (`left`), its target, or the
configuration of an `Avoids` goal (`avoid`). -/
def stepByExec (which : String) : TacticM Bool := do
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
        unless ty.getAppNumArgs > 1 do throwError "stepByExec: expected Config.IsRefinedBy"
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
        solveHwfMem gs.head!
        assignEventGoal gs[1]! ev
        pure gs.tail
      setGoals gs
    | "event-refined" =>
      -- both sides emit events that differ, the source's refined by the target's (a frozen
      -- value passed where the source passes `poison`, ...)
      let g ← getMainGoal
      let gs ← g.withContext do
        let ty ← instantiateMVars (← g.getType)
        unless ty.getAppNumArgs > 2 do throwError "stepByExec: expected Config.IsRefinedBy"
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
        solveHwfMem gs.head!
        for (i, ev) in [(1, evX), (4, evY)] do
          assignEventGoal gs[i]! ev
        -- the events' refinement, by simplification
        let he := gs[5]!
        setGoals [he]
        evalStep (← `(tactic| intro _ _))
        unless ← tryStep (evalStep (← `(tactic| exact TraceEvent.IsRefinedBy.refl _))) do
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
        unless ty.getAppNumArgs > 1 do throwError "stepByExec: expected Config.Avoids"
        let cX := ty.getArg! 1
        let dflt ← mkAppOptM ``Inhabited.default #[some (mkConst ``LeanNanoLlvm.OracleState), none]
        let ex ← mkAppM `LeanNanoLlvm.Semantics.execStep #[dflt, cX]
        let ev ← withTransparency .default <| whnf (← mkAppM ``Prod.fst #[ex])
        unless ev.isAppOfArity ``Option.some 2 do throwError "stepByExec: the source emits no event"
        let lem ← mkConstWithFreshMVarLevels `LeanNanoLlvm.Refinement.Config.Avoids.of_exec_event_det
        let gs ← g.apply lem
        -- the goals: hcf, hdet, hev (`… = some ?e`), the continuation
        assignEventGoal gs[2]! ev
        pure gs
      setGoals gs
    | _ =>
      let l := mkIdent `LeanNanoLlvm.Refinement.Config.Avoids.of_exec_det
      evalStep (← `(tactic| refine $l:ident ?_ ?_ ?_ ?_))
    let _ := g0
    symexecDebug fun _ => do return s!"stepByExec {which}: goals {← (← getGoals).mapM fun g => g.getTag}"
    -- the side conditions come first, in order; the continuation is the last goal
    let n := if which == "left" then 1
      else if which == "event" || which == "event-refined" then 4 else 3
    let gs ← expectGoalsAtLeast (n + 1) "stepByExec: unexpected goals"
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
      discard <| tryStep (evalStep (← `(tactic| simp [TraceEvent.IsRefinedBy, RegisterValue.IsRefinedByList,
        RegisterValue.IsRefinedBy, SeenIsRefinedBy, SeenObjsIsRefinedBy, ViewsIsRefinedBy, OptViewIsRefinedBy] at $nm:ident)))
    simpAfterStep
    execFallbackUsed.set true
    symexecDebug fun _ => return s!"stepByExec {which}: ok"
    return true
  catch e =>
    symexecDebug fun _ => do return s!"stepByExec {which}: failed {(← e.toMessageData.toString).take 150}"
    symexecLog fun _ => do return s!"  stepByExec {which} failed: {(← e.toMessageData.toString).take 1500}"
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
def trySplitIte : TacticM Bool := do
  -- a condition an earlier split decided: rewrite with that split's hypothesis instead of
  -- splitting again
  let decided ← withMainContext do
    let lctx ← getLCtx
    return lctx.foldl (init := #[]) fun acc d =>
      if !d.isImplementationDetail && (d.userName.toString.startsWith "h_ite_sym") then
        acc.push d.userName else acc
  unless decided.isEmpty do
    let ids := decided.map mkIdent
    if ← trySimpProgress (evalStep (← `(tactic| simp only [$[$ids:ident],*, ↓reduceIte, not_false_eq_true]))) then
      return true
  tryStep do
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
    let some condExpr := cond? | failure
    -- a condition with a trivial part (`c ∧ False`, the conjunct of an absent flag): simplified
    if (condExpr.find? fun x => x.isConstOf ``False || x.isConstOf ``True).isSome then
      if ← trySimpProgress (evalStep (← `(tactic| simp only [and_false, false_and, and_true, true_and, or_false,
          false_or, ↓reduceIte]))) then
        return
    -- a closed condition (`True ∧ True`, `(255#8 == 0#8) = true`, ...): decided, not split
    if !condExpr.hasFVar && !condExpr.hasMVar then
      if ← trySimpProgress (evalStep (← `(tactic| simp (config := { decide := true }) only [↓reduceIte, and_self,
          and_true, true_and, Bool.and_self, Bool.and_true, Bool.true_and]))) then
        return
    symexecLog fun _ => do return s!"  split ite on {← withMainContext do pure ((← ppExpr condExpr).pretty.take 200)}"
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
      discard <| tryStep (evalStep (← `(tactic| simp only [and_false, false_and, not_true_eq_false] at $hName:ident)))
      if (← getGoals).isEmpty then continue
      discard <| tryStep (evalStep (← `(tactic| simp only [$hName:ident, ↓reduceIte, not_false_eq_true])))
      simpValueAttrs
      simpAfterStep
      out := out ++ (← getGoals)
    setGoals out

/-- A configuration the O(1) inspection does not recognize (e.g. a `match` on a return attribute's
check of a concrete value): evaluate it (default transparency, its structure only) and use the
result if it is a configuration or an `ite` of them. `idx` is its argument position in the goal. -/
def revealConfigArg (idx : Nat) : TacticM Bool := do
  if (← IO.getEnv "LNL_SYMEXEC_NO_REVEAL").isSome then return false
  tryStep do
    let g ← getMainGoal
    let ty ← instantiateMVars (← g.getType)
    unless ty.getAppNumArgs > idx do throwError "revealConfigArg: arity"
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

/-- `llvm_reveal_config idx`: evaluate the `idx`-th configuration argument of the goal to a
    constructor (used by `llvm_symexec` and `llvm_refine??` scripts). -/
elab "llvm_reveal_config " idx:num : tactic => do
  unless ← revealConfigArg idx.getNat do
    throwError "llvm_reveal_config {idx.getNat}: failed"
end Tactics

end LeanNanoLlvm.Refinement
