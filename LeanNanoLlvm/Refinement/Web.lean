import LeanNanoLlvm.Refinement.LlText
import LeanNanoLlvm.Tactic.Refine
import LeanNanoLlvm.Tactic.Disprove

/-! Lean commands used by the browser playground. The LLVM input is carried as string literals,
and the editable tactic script is written into the theorem's proof as it is, so that positions in
the script editor are positions in the checked file. `#llvm_web_certify` then makes sure the
script stayed inside the proof. -/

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

/-- Whether `text` is only whitespace and comments. `line`: inside a line comment; `depth`: the
number of open block comments. -/
def blank : List Char → (line : Bool) → (depth : Nat) → Bool
  | [], _, depth => depth == 0
  | '\n' :: cs, true, depth => blank cs false depth
  | _ :: cs, true, depth => blank cs true depth
  | '/' :: '-' :: cs, false, depth => blank cs false (depth + 1)
  | '-' :: '/' :: cs, false, depth + 1 => blank cs false depth
  | '-' :: '-' :: cs, false, 0 => blank cs true 0
  | c :: cs, false, 0 => c.isWhitespace && blank cs false 0
  | _ :: cs, false, depth + 1 => blank cs false (depth + 1)

/-- Axioms a certified proof may use: Lean's standard axioms, and the axioms that trust Lean's
compiler, which `bv_decide` and `native_decide` proofs use. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
def compilerAxioms : Array Name := #[``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler]

/-- Print `LLVM_WEB_CERTIFIED` if the theorem `name` was checked, and the file has nothing
between its proof and this command. The page writes the tactic script into the proof; a script
that ends the proof early and adds commands of its own is not certified. A proof that trusts the
compiler prints `LLVM_WEB_CERTIFIED compiler`. -/
elab "#llvm_web_certify " name:ident : command => do
  let env ← getEnv
  let some (.thmInfo _) := env.checked.get.find? name.getId
    | throwError "Lean did not accept {name.getId} as a theorem"
  let axioms ← collectAxioms name.getId
  -- An incomplete proof has errors or warnings of its own, so this says no more than needed.
  if axioms.contains ``sorryAx then
    throwError "{name.getId} is not certified: its proof is incomplete."
  let some ranges ← findDeclarationRanges? name.getId
    | throwError "Lean did not record where {name.getId} is"
  let fileMap ← getFileMap
  let proofEnd := fileMap.ofPosition ranges.range.endPos
  let here := (← getRef).getPos?.getD proofEnd
  let between := String.fromUTF8! (fileMap.source.toUTF8.extract proofEnd.byteIdx here.byteIdx)
  unless blank between.toList false 0 do
    throwError "The tactic script must stay inside the proof of {name.getId}, \
      but the proof ended before the script did, and the rest was read as commands."
  let unexpected := axioms.filter (fun ax => !(standardAxioms ++ compilerAxioms).contains ax)
  unless unexpected.isEmpty do
    throwError "Proof depends on unsupported axioms: {unexpected.toList}"
  let compiler := axioms.any compilerAxioms.contains
  report (if compiler then "LLVM_WEB_CERTIFIED compiler" else "LLVM_WEB_CERTIFIED")

end LeanNanoLlvm.Web
