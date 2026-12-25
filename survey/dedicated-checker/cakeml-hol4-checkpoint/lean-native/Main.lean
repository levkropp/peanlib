import BoundStream
import AuthorizedCarryTarget
open Peanis PAData
def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let txt ← IO.FS.readFile path
  let result := do
    let parsed ← (parseStream txt).toOption
    let r ← selectRoots parsed.nodes parsed.targetId parsed.certId
    if accept .pa r.target r.certificate then some () else none
  IO.println (if result.isSome then "ACCEPT" else "REJECT")
  return 0
