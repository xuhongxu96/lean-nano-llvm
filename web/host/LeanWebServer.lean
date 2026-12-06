import Lean

/-! A persistent Lean frontend for the browser playground.

The browser runtime pays for imports by copying and relocating every `.olean`, so each check
reuses the environment of the previous one when the header imports are unchanged. Requests arrive
through a shared-memory mailbox (`web-host.c`) as JSON:

* `{"check": file}` checks a file. The response is Lean's messages, in the same JSON form as
  `lean --json`. A check reuses the unchanged start of the previous one (Lean's incremental
  elaboration, as in an editor), so editing the end of a proof re-runs only what changed.
* `{"goals": position}` answers with the goals at an LSP position of the last checked file, as the
  editor's goal view shows them: `{"goals": ["⊢ …", …]}`, or `{"goals": null}` outside a proof.
* `{"hover": position}` answers with the hover text there: `{"hover": {"contents", "range"}}`, or
  `{"hover": null}`.

Each response ends with a completion line carrying the exit code. -/

namespace LeanWebServer

open Lean Elab Server

@[extern "lean_web_next_request"]
opaque nextRequest : IO String

@[extern "lean_web_token"]
opaque token : IO String

/-- The completion marker the worker waits for. The worker passes a random token as the
program argument so output printed by checked code cannot end a response early. -/
def doneMarker (token : String) : String := s!"\x1eLEAN_WEB_DONE {token} "

/-- `bv_decide` runs the SAT solver `cadical`, which the browser runtime has built in
(`web-host.c`). Without this option it would look for the solver next to the Lean executable. -/
def options : Options := ({} : Options).set `sat.solver "cadical"

structure Session where
  imports : String
  env : Environment
  /-- The last check of a file with these imports: reused by the next check, and queried. -/
  last? : Option IncrementalState := none

def check (session : IO.Ref (Option Session)) (input : String) : IO UInt32 := do
  let inputCtx := Parser.mkInputContext input "/Rewrite.lean"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let key := toString (headerToImports header)
  let (env, messages, last?) ← match ← session.get with
    | some cached => if cached.imports == key then pure (cached.env, messages, cached.last?) else load key header messages inputCtx
    | none => load key header messages inputCtx
  let commandState := Command.mkState (env.setMainModule `Rewrite) messages options
  let state ← IO.processCommandsIncrementally inputCtx parserState commandState last?
  session.modify (·.map ({ · with last? := some state }))
  let messages := state.commandState.messages
  for message in messages.toList do
    IO.println (← message.toJson).compress
  return if messages.hasErrors then 1 else 0
where
  load key header messages inputCtx := do
    -- A new environment: the previous check cannot be reused.
    session.set none
    let (env, messages) ← processHeader header {} messages inputCtx (leakEnv := true)
    unless messages.hasErrors do
      session.set (some { imports := key, env })
    return (env, messages, none)

/-- The goals at `position` in the last check, as `$/lean/plainGoal` finds them for an editor. -/
def goals (state : IncrementalState) (position : Lsp.Position) : IO Json := do
  let text := state.inputCtx.fileMap
  let hoverPos := text.lspPosToUtf8Pos position
  let mut found := false
  let mut goals : Array String := #[]
  for tree in state.commandState.infoState.trees do
    for result in tree.goalsAt? text hoverPos do
      found := true
      let tactic := result.tacticInfo
      let mctx := if result.useAfter then tactic.mctxAfter else tactic.mctxBefore
      let shown := if result.useAfter then tactic.goalsAfter else tactic.goalsBefore
      let context := { result.ctxInfo with mctx }
      goals := goals ++ (← context.runMetaM {} (shown.toArray.mapM fun goal => return toString (← Meta.ppGoal goal)))
  return Json.mkObj [("goals", if found then toJson goals else Json.null)]

/-- The hover text at `position` in the last check, as `textDocument/hover` finds it. -/
def hover (state : IncrementalState) (position : Lsp.Position) : IO Json := do
  let text := state.inputCtx.fileMap
  let hoverPos := text.lspPosToUtf8Pos position
  for tree in state.commandState.infoState.trees do
    if let some { ctx, info, .. } := tree.hoverableInfoAtM? (m := Id) hoverPos then
      if let some range := info.range? then
        if let some shown ← info.fmtHover? ctx then
          return Json.mkObj [("hover", Json.mkObj [
            ("contents", toJson (toString shown.fmt)), ("range", toJson (range.toLspRange text))])]
  return Json.mkObj [("hover", Json.null)]

/-- Answer a goal or hover query from the last check. -/
def query (session : IO.Ref (Option Session)) (key : String) (position : Json)
    (answer : IncrementalState → Lsp.Position → IO Json) : IO UInt32 := do
  let position ← IO.ofExcept (fromJson? position : Except String Lsp.Position)
  let reply ← match (← session.get).bind (·.last?) with
    | some state => answer state position
    | none => pure (Json.mkObj [(key, Json.null)])
  IO.println reply.compress
  return 0

def handle (session : IO.Ref (Option Session)) (request : String) : IO UInt32 := do
  let request ← IO.ofExcept (Json.parse request)
  if let .ok file := request.getObjValAs? String "check" then
    check session file
  else if let .ok position := request.getObjVal? "goals" then
    query session "goals" position goals
  else if let .ok position := request.getObjVal? "hover" then
    query session "hover" position hover
  else
    throw (IO.userError s!"unknown request {request.compress}")

-- `repeat`, not a `partial` recursion: the repository has no `partial` definitions
-- (scripts/check_no_partial.sh).
def loop (marker : String) (session : IO.Ref (Option Session)) : IO Unit := do
  repeat
    let input ← nextRequest
    let code ← try handle session input catch error => do
      IO.eprintln s!"error: {error}"
      pure 1
    IO.println s!"{marker}{code}"
    (← IO.getStdout).flush

@[export lean_web_serve]
unsafe def serve : IO Unit := do
  -- `findSysroot` resolves the executable with `realpath`, which the browser filesystem lacks.
  -- The worker mounts the libraries at `/lib/lean`, the layout under sysroot `/`.
  initSearchPath "/"
  enableInitializersExecution
  loop (doneMarker (← token)) (← IO.mkRef none)

end LeanWebServer
