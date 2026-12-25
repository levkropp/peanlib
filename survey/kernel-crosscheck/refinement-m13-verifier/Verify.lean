import VerifierCore
open Peanis
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "expected bound NDJSON path"; return 2
  let start ← IO.monoMsNow
  let input ← IO.FS.readFile path
  let decoded ← match PAData.decodeFile input with
    | .ok x => pure x
    | .error m => throw (IO.userError m)
  let decodedAt ← IO.monoMsNow
  IO.println s!"exact constructor roots: {decoded.targetId}/{decoded.certId}; expr rows={decoded.exprCount}; data rows={decoded.dataCount}; decode ms={decodedAt-start}"
  let start' ← IO.monoMsNow
  let mut s := ReplayBlock.start decoded.certificate
  let mut all := ReplayBlock.allowed .pa decoded.target
  for _ in [:9] do
    let q := ReplayBlock.take .pa s 24
    all := all && q.passed
    s := q.rest
  let tail := ReplayBlock.done .pa decoded.target s
  let stop' ← IO.monoMsNow
  IO.println s!"actual 9 blocks: {all}; tail: {tail}; ms={stop'-start'}"
  let start'' ← IO.monoMsNow
  let ok := (PACompute.verify decoded.target decoded.certificate).isSome
  let stop'' ← IO.monoMsNow
  IO.println s!"actual full verify: {ok}; ms={stop''-start''}"
  return if all && tail && ok then 0 else 1