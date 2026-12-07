import Lean

/-! Lean's language server for the browser playground.

This runs Lean's own file worker (`Lean.Server.FileWorker`), the program an editor such as
VS Code talks to for one open file. So the page gets everything that server does: incremental
checking, diagnostics, hovers, completion, and the interactive goals of the infoview.

A browser has no processes and no pipes, so the worker's standard streams are replaced:

* Its input is a queue the page fills (`web-host.c`). Each entry is one message of the Language
  Server Protocol, as JSON.
* Each message it writes goes to stdout as one line that starts with `marker`.

Natively the file worker is started by the watchdog (`lean --server`), which also restarts it
when the imports of the file change. Here nothing can restart it, and the page always sends the
same imports (`src/proof.ts`). -/

namespace LeanWebServer

open Lean

@[extern "lean_web_next_request"]
opaque nextRequest : IO String

@[extern "lean_web_token"]
opaque token : IO String

/-- Starts each line that carries a message. The page passes a random token as the program
argument, so output printed by checked code cannot pass for a message of the server. -/
def marker (token : String) : String := s!"\x1eLEAN_WEB_LSP {token} "

/-- `bv_decide` runs the SAT solver `cadical`, which the browser runtime has built in
(`web-host.c`). Without this option it would look for the solver next to the Lean executable. -/
def options : Options := ({} : Options).set `sat.solver "cadical"

/-- The worker's stdin: the page's messages, each framed with the header the worker reads. -/
def input : IO IO.FS.Stream := do
  -- The bytes of the current message, and how many of them were read.
  let buffer ← IO.mkRef (ByteArray.empty, 0)
  let fill : IO (ByteArray × Nat) := do
    let (bytes, read) ← buffer.get
    if read < bytes.size then return (bytes, read)
    let body := (← nextRequest).toUTF8
    let bytes := s!"Content-Length: {body.size}\r\n\r\n".toUTF8 ++ body
    buffer.set (bytes, 0)
    return (bytes, 0)
  let take (count : ByteArray → Nat → Nat) : IO ByteArray := do
    let (bytes, read) ← fill
    let stop := read + count bytes read
    buffer.set (bytes, stop)
    return bytes.extract read stop
  return {
    flush := pure ()
    read := fun size => take fun bytes read => min size.toNat (bytes.size - read)
    write := fun _ => throw (IO.userError "the input stream is read-only")
    getLine := do
      let line ← take fun bytes read => Id.run do
        let mut stop := read
        while stop < bytes.size && bytes[stop]! != 10 do
          stop := stop + 1
        return min bytes.size (stop + 1) - read
      return String.fromUTF8! line
    putStr := fun _ => throw (IO.userError "the input stream is read-only")
    isTty := pure false
  }

/-- The worker's stdout. The worker writes each message with one `putStr`: a header, an empty
line, and the JSON, which has no line breaks. Only the JSON is passed on. -/
def output (stdout : IO.FS.Stream) (marker : String) : IO.FS.Stream :=
  let send (message : String) : IO Unit := do
    let json := match message.splitOn "\r\n\r\n" with
      | _ :: body@(_ :: _) => "\r\n\r\n".intercalate body
      | _ => message
    stdout.putStr s!"{marker}{json}\n"
    stdout.flush
  { flush := pure ()
    read := fun _ => throw (IO.userError "the output stream is write-only")
    write := fun bytes => send (String.fromUTF8! bytes)
    getLine := throw (IO.userError "the output stream is write-only")
    putStr := send
    isTty := pure false }

@[export lean_web_serve]
unsafe def serve : IO Unit := do
  -- `findSysroot` resolves the executable with `realpath`, which the browser filesystem lacks.
  -- The worker mounts the libraries at `/lib/lean`, the layout under sysroot `/`.
  initSearchPath "/"
  enableInitializersExecution
  -- Take the real streams first: the worker redirects them while it runs checked code.
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  Server.FileWorker.initAndRunWorker (← input) (output stdout (marker (← token))) stderr options

end LeanWebServer
