import AuthorizedCarryTarget
import TargetAuthority
open PAData
def projectorPath : String :=
  "C:/Users/Med/AppData/Local/Temp/peanis-target-only-m13/m13_target_projector.exe"
def main (args : List String) : IO UInt32 := do
  let [candidate] := args | IO.eprintln "one untrusted certificate-only file"; return 2
  let t0 ← IO.monoMsNow
  let .some expected := AuthorizedCarryTarget.expectedTarget | IO.eprintln "authorized target unavailable"; return 3
  let out ← IO.Process.output {cmd := projectorPath,args := #[candidate]}
  let t1 ← IO.monoMsNow
  if out.exitCode != 0 then
    IO.eprintln out.stderr
    return 4
  IO.eprint out.stderr
  let parsed ← match parseStream out.stdout with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let t2 ← IO.monoMsNow
  let ok := (checkAgainst expected parsed).isSome
  let t3 ← IO.monoMsNow
  IO.println s!"fresh authorized theorem result={ok}; rows={parsed.nodes.length} T={parsed.targetId} P={parsed.certId}; gate+target={t1-t0}ms parse={t2-t1}ms data+accept={t3-t2}ms total={t3-t0}ms"
  return if ok then 0 else 1