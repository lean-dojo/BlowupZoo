import Lean.Elab.Import
import Lean.Data.Json

open Lean

private def expect {α : Type} : Except String α → IO α
  | .ok x => pure x
  | .error e => throw (IO.userError e)

/-- Parse only Lean's module header; source strings and body commands are not imports. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let request ← expect (Json.parse line)
    let source ← expect (request.getObjValAs? String "source")
    let name ← expect (request.getObjValAs? String "name")
    let (imports, _, messages) ← Lean.Elab.parseImports source (some name)
    let response := Json.mkObj [
      ("imports", toJson (imports.map fun entry => entry.module.toString)),
      ("has_errors", toJson messages.hasErrors)]
    output.putStrLn response.compress
    output.flush
