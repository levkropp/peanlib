import BoundStream
open PAData
/-- Fixed locally built, exact authenticated Rust projector. The demo never
accepts a caller-supplied projector, expected bytes, root IDs or stream. -/
def projectorPath : String :=
  "C:/Users/Med/AppData/Local/Temp/slean-decoder-refinement/target/release/examples/m12_projector.exe"

def main (args : List String) : IO UInt32 := do
  let [candidate] := args | IO.eprintln "usage: one candidate path"; return 2
  let t0 ← IO.monoMsNow
  let out ← IO.Process.output {cmd := projectorPath, args := #[candidate]}
  let t1 ← IO.monoMsNow
  if out.exitCode != 0 then
    IO.eprintln s!"authenticated projector rejected: {out.stderr}"
    return 3
  IO.eprint out.stderr
  let parsed ← match parseStream out.stdout with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let t2 ← IO.monoMsNow
  let accepted := (checkBound parsed).isSome
  let t3 ← IO.monoMsNow
  IO.println s!"projected rows={parsed.nodes.length}, target={parsed.targetId}, certificate={parsed.certId}"
  IO.println s!"restricted verified result={accepted}, projector={t1-t0}ms, parse={t2-t1}ms, data+accept={t3-t2}ms, total={t3-t0}ms"
  return if accepted then 0 else 1