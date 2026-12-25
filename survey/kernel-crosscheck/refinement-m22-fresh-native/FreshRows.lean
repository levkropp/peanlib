import SharedEmitter
import AuthorizedCarryTarget
open Lean Peanis PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
-- No addDecl, no kernel check of the candidate theorem here. Output only
-- exact raw emitted expression data for the independent restricted checker.
def emitRows (type proof : Expr) : IO Unit := do
  let mut todo := #[(type,false),(proof,false)]
  let mut ids : Std.HashMap Expr Nat := {}
  let mut rows : Array String := #[]
  while !todo.isEmpty do
    let (e,done) := todo.back!
    todo := todo.pop
    if ids.contains e then continue
    if !done then
      match e with
      | .app f a => todo := ((todo.push (e,true)).push (a,false)).push (f,false)
      | _ => todo := todo.push (e,true)
    else
      let row ← match e with
        | .const n ls =>
          let u ← match ls with
           | [] => pure "none"
           | [.zero] => pure "0"
           | [.succ .zero] => pure "1"
           | _ => throw (IO.userError "unsupported universe")
          pure s!"C {n} {u}"
        | .lit (.natVal n) => pure s!"N {n}"
        | .app f a =>
          let .some fi := ids[f]? | throw (IO.userError "child missing")
          let .some ai := ids[a]? | throw (IO.userError "child missing")
          pure s!"A {fi} {ai}"
        | _ => throw (IO.userError "unsupported expression")
      let id := rows.size
      rows := rows.push row
      ids := ids.insert e id
  let .some ti := ids[type]? | throw (IO.userError "type missing")
  let .some pi := ids[proof]? | throw (IO.userError "proof missing")
  let out := String.intercalate "\n" (rows.toList ++ [s!"T {ti}",s!"P {pi}"]) ++ "\n"
  IO.FS.writeFile "FreshRows.txt" out
  IO.println s!"fresh raw direct witness emitted: {rows.size} distinct rows, type root {ti}, proof root {pi}; no candidate declaration registration"
run_cmd do
  let input ← IO.FS.readFile "candidate.stream"
  let .ok parsed := parseStream input | throwError "bad candidate"
  let .some expected := AuthorizedCarryTarget.expectedTarget | throwError "target missing"
  let .some root := selectRoots parsed.nodes parsed.targetId parsed.certId | throwError "bad roots"
  unless root.target==expected do throwError "target mismatch"
  let fresh : Peanis.Proof := .app expected (.intro .hyp) root.certificate
  let .some ((ty,proof),n) := SharedDirect.run expected fresh | throwError "untrusted emitter rejected"
  IO.println s!"fresh emitter cache {n}"
  emitRows ty proof

