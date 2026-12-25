import Peanis.Notation
open Lean Peanis Peanis.Protocol

def renderAuthorizedTarget (text : String) : Except String String := do
  let j ← Json.parse text
  let [.str "pa", goal, .str "?"] := args j | throw "expected independent PA task only"
  let p ← readForm goal
  unless p.scoped 0 0 && p.firstOrder do throw "authorized task must be closed first-order PA"
  return (formJson p).compress

def main (argv : List String) : IO UInt32 := do
  let [task] := argv | IO.eprintln "expected one authorized task path"; return 2
  let text ← IO.FS.readFile task
  match renderAuthorizedTarget text with
  | .ok goal => IO.println goal; return 0
  | .error error => IO.eprintln error; return 1

