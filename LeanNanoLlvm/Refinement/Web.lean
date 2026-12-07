import LeanNanoLlvm.Refinement.LlText
import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove

/-! Lean commands used by the browser playground. The LLVM input is carried as string literals,
and the user's Lean text is written into the file as it is, so that positions in the editor are
positions in the checked file (after a line offset). -/

namespace LeanNanoLlvm.Web

open Lean Elab Command Tactic

/-- Tell the page `line`. The command-line `lean` prints it. In the language server it is a
silent message at the command: the page reads it there, and the infoview does not show it. -/
def report (line : String) : CommandElabM Unit := do
  if Elab.inServer.get (← getOptions) then
    logAt (← getRef) line (severity := .information) (isSilent := true)
  else
    liftIO <| IO.println line

/-- Print the module's functions (or its parse error) for the page's function menus. -/
elab "#llvm_web_functions " ir:str : command => do
  let result := match AST.Parser.parseLlvmModule ir.getString with
    | .ok m => Json.mkObj [
        ("functions", toJson <| m.topLevel.entities.filterMap fun
          | .definition d => some (LlText.functionSelector d.prototype.name)
          | _ => none),
        ("hasGlobals", toJson <| m.topLevel.entities.any fun
          | .global _ => true
          | _ => false)]
    | .error e => Json.mkObj [("error", toJson e)]
  let record := Json.mkObj [("result", result)]
  report ("LLVM_WEB_FUNCTIONS " ++ record.compress)

/-- Axioms a certified proof may use: Lean's standard axioms, and the axioms that trust Lean's
compiler, which `bv_decide` and `native_decide` proofs use. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
def compilerAxioms : Array Name := #[``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler]

/-! ### The theorem of the page

The page never lets its user write the statement. `llvm_web_goal` builds it, as an expression,
from the functions to compare; `llvm_theorem := proof` proves it; `#llvm_web_certify` checks that
the theorem in the environment states exactly that. The user's text (definitions before the goal,
lemmas after it) can then define what it likes, such as notation: the statement does not go
through syntax again. -/

/-- The refinement of two definitions, and of two definitions in an environment. The statement
is made of the bodies of these, so it holds the library's own instance of `⊒`. -/
private def refines (x y : AST.Definition) : Prop := x ⊒ y
private def refinesIn (env : Refinement.RefinementEnv) (x y : AST.Definition) : Prop := x ⊒⟨env⟩ y

/-- What the page asked to be proved. -/
structure Goal where
  /-- The statement: closed, with a `∀` for each parameter of the definitions. -/
  statement : Expr
  disprove : Bool
  /-- The precondition, over the parameters (`fun params => pre`), if there is one. -/
  pre? : Option Expr := none
  /-- The statement for a reader, when printing the expression would not be one. -/
  text? : Option String := none
  deriving Inhabited

initialize goalExt : EnvExtension (Option Goal) ← registerEnvExtension (pure none)

/-- The name of the theorem `llvm_theorem` adds. -/
def theoremName : Name := `rewrite

private def unfold1 (e : Expr) : MetaM Expr := do
  return (← Meta.unfoldDefinition? e).getD e

/-- The statement about the constants `src` and `tgt`, and `pre` and `env` if they are defined:
`∀ params, pre params → src params ⊒⟨env params⟩ tgt params`. All take the same parameters. -/
private def definitionsGoal (disprove : Bool) : MetaM Goal := do
  let env ← getEnv
  let const (n : Name) (required : Bool) : MetaM (Option ConstantInfo) := do
    match env.find? n with
    | some c =>
      unless c.levelParams.isEmpty do throwError "`{n}` must not have universe parameters"
      return some c
    | none => if required then throwError "Define `{n}`: the function to compare" else return none
  let some src ← const `src true | unreachable!
  let some tgt ← const `tgt true | unreachable!
  let pre? ← const `pre false
  let env? ← const `env false
  Meta.forallTelescope src.type fun params body => do
    unless body.isConstOf ``AST.Definition do
      throwError "`src` must be an `AST.Definition` (after its parameters), not{indentExpr body}"
    for param in params do
      if ← Meta.isProp (← Meta.inferType param) then
        throwError "`src` takes a proof of{indentExpr (← Meta.inferType param)}\nas a parameter. \
          Write what the rewrite assumes as `def pre … : Prop` instead."
    let applied (c : ConstantInfo) (type : Expr) : MetaM Expr := do
      let expected ← Meta.mkForallFVars params type
      unless ← Meta.isDefEq c.type expected do
        throwError "`{c.name}` must take the parameters of `src`: its type must be{indentExpr expected}\nnot{indentExpr c.type}"
      return mkAppN (mkConst c.name) params
    -- A side that is another definition applied (`def src (w) := addDef w`) is stated as that
    -- one, which the tactics know how to unfold; a side written out is stated by its name.
    let named (e : Expr) : MetaM Expr := do
      let some body ← Meta.unfoldDefinition? e | return e
      let .const head _ := body.getAppFn | return e
      return if (← getEnv).isConstructor head then e else body
    let x ← named (mkAppN (mkConst src.name) params)
    let y ← named (← applied tgt (mkConst ``AST.Definition))
    let refinement ← match env? with
      | some c => unfold1 (mkApp3 (mkConst ``refinesIn) (← named (← applied c (mkConst ``Refinement.RefinementEnv))) x y)
      | none => unfold1 (mkApp2 (mkConst ``refines) x y)
    let mut statement := refinement
    let mut preFn? := none
    if let some c := pre? then
      -- the hypothesis reads as `pre` was written, not as `pre w`
      let hyp ← unfold1 (← applied c (mkSort levelZero))
      statement ← mkArrow hyp statement
      preFn? := some (← Meta.mkLambdaFVars params hyp)
    statement ← Meta.mkForallFVars params statement
    if disprove then statement := mkNot statement
    return { statement, disprove, pre? := preFn? }

syntax goalMode := &"prove" <|> &"disprove"

private def setGoal (mode : TSyntax ``goalMode) (make : Bool → TermElabM Goal) : CommandElabM Unit := do
  if (goalExt.getState (← getEnv)).isSome then
    throwError "The page states the theorem, once: remove `llvm_web_goal`."
  let disprove := (mode.raw.reprint.getD "").trimAscii.toString == "disprove"
  let goal ← liftTermElabM do
    let goal ← make disprove
    Term.synthesizeSyntheticMVarsNoPostponing
    let statement ← instantiateMVars goal.statement
    if statement.hasMVar || statement.hasFVar then throwError "The theorem is not complete:{indentExpr statement}"
    return { goal with statement }
  modifyEnv (goalExt.setState · (some goal))
  let text ← match goal.text? with
    | some text => pure text
    | none => liftTermElabM do return toString (← Meta.ppExpr goal.statement)
  report ("LLVM_WEB_GOAL " ++ (Json.mkObj [("statement", toJson text)]).compress)

/-- `llvm_web_goal prove "<module>" "@a" "@b"`: the page's theorem is that `@a` of the module is
refined by `@b` (`disprove`: that it is not). -/
elab "llvm_web_goal " mode:goalMode ir:str src:str tgt:str : command =>
  setGoal mode fun disprove => do
    let statement ← Term.elabTerm (← `(ll_refines% $ir $src $tgt)) (some (mkSort levelZero))
    let text := s!"{src.getString} ⊒ {tgt.getString}"
    return { statement := if disprove then mkNot statement else statement, disprove,
             text? := some (if disprove then s!"¬ ({text})" else text) }

/-- `llvm_web_goal prove`: the page's theorem is about the definitions `src` and `tgt` of the
file, for all of their parameters, assuming `pre` and in `env` if those are defined. -/
elab "llvm_web_goal " mode:goalMode : command =>
  setGoal mode fun disprove => definitionsGoal disprove

/-- The statement of the page's theorem (see `llvm_web_goal`). -/
elab "llvm_web_statement%" : term => do
  let some goal := goalExt.getState (← getEnv) | throwError "The page has not stated a theorem."
  return goal.statement

/-- `llvm_web_intro% proof`: `proof`, with the parameters of the page's theorem, and `h` for its
precondition, in scope under the names they were defined with. -/
elab "llvm_web_intro% " proof:term : term <= expected => do
  let expected ← instantiateMVars expected
  Meta.forallTelescope expected fun fvars body => do
    -- give the names as written (`w`, not `w✝`), and `h` for the precondition
    let mut lctx ← getLCtx
    for fvar in fvars do
      let decl ← fvar.fvarId!.getDecl
      let name := if decl.userName.hasMacroScopes || decl.userName.isAnonymous || decl.userName == `a
        then `h else decl.userName
      lctx := lctx.setUserName fvar.fvarId! name.eraseMacroScopes
    Meta.withLCtx lctx (← Meta.getLocalInstances) do
      let value ← Term.elabTermEnsuringType proof body
      Meta.mkLambdaFVars fvars value

/-- `llvm_theorem := proof`: prove the page's theorem. In a proof of a refinement, the parameters
of `src` are in scope, and `h` is the precondition. -/
macro (name := llvmTheorem) "llvm_theorem" " := " proof:term : command =>
  `(theorem $(mkIdent theoremName) : llvm_web_statement% := llvm_web_intro% $proof)

/-- Values tried for the parameters when looking for a case in which the precondition holds. -/
private def witnesses : List Nat := [8, 32, 1, 64, 16, 0, 2, 4, 7, 128]

/-- Whether some values of the parameters make the precondition true: `some true` if found.
`none`: it is not known (the parameters are not all `Nat`, or no value tried was decided). -/
private def preHolds (pre : Expr) : MetaM (Option Bool) :=
  Meta.lambdaTelescope pre fun params _ => do
    for param in params do
      unless (← Meta.inferType param).isConstOf ``Nat do return none
    for n in witnesses do
      let prop := (pre.beta (params.map fun _ => mkNatLit n)).headBeta
      try
        let inst ← Meta.synthInstance (mkApp (mkConst ``Decidable) prop)
        let value ← Meta.whnfD (mkApp2 (mkConst ``Decidable.decide) prop inst)
        if value.isConstOf ``Bool.true then return some true
      catch _ => pure ()
    return none

/-- Print `LLVM_WEB_CERTIFIED` if Lean checked the page's theorem: `rewrite` is a theorem, its
statement is the one `llvm_web_goal` made, and its proof is complete and uses no axioms but
Lean's. A proof that trusts the compiler prints `LLVM_WEB_CERTIFIED compiler`. The record after
it says whether the precondition can hold (`"pre"`: `true`, or `null` when that is not known). -/
elab "#llvm_web_certify" : command => do
  let env ← getEnv
  let some goal := goalExt.getState env | throwError "The page has not stated a theorem."
  let some (.thmInfo info) := env.checked.get.find? theoremName
    | throwError "Prove the theorem with `llvm_theorem := …`."
  unless info.type == goal.statement do
    throwError "`{theoremName}` is not the page's theorem. Prove it with `llvm_theorem := …`."
  let axioms ← collectAxioms theoremName
  -- An incomplete proof has errors or warnings of its own, so this says no more than needed.
  if axioms.contains ``sorryAx then
    throwError "{theoremName} is not certified: its proof is incomplete."
  let unexpected := axioms.filter (fun ax => !(standardAxioms ++ compilerAxioms).contains ax)
  unless unexpected.isEmpty do
    throwError "Proof depends on unsupported axioms: {unexpected.toList}"
  let compiler := axioms.any compilerAxioms.contains
  let pre : Json ← match goal.pre?, goal.disprove with
    | some pre, false => liftTermElabM do return toJson (← preHolds pre)
    | _, _ => pure (toJson true)
  report s!"LLVM_WEB_CERTIFIED{if compiler then " compiler" else ""} {(Json.mkObj [("pre", pre)]).compress}"

end LeanNanoLlvm.Web
