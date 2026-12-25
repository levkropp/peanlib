import AuthorizedTarget
open PAData

/-- Here the stream is intentionally untrusted candidate data. Expected
sentence is fixed separately by AuthorizedTarget, never taken from this file. -/
def main (args : List String) : IO UInt32 := do
  let [candidate] := args | IO.eprintln "one untrusted candidate stream path"; return 2
  let t0 ← IO.monoMsNow
  let .some expected := expectedTarget | IO.eprintln "authorized target decode failed"; return 4
  let content ← IO.FS.readFile candidate
  let t1 ← IO.monoMsNow
  let parsed ← match parseStream content with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let t2 ← IO.monoMsNow
  let ok := (checkAgainst expected parsed).isSome
  let t3 ← IO.monoMsNow
  IO.println s!"target-only authorized result={ok}, rows={parsed.nodes.length}, input+expected={t1-t0}ms, parse={t2-t1}ms, data+accept={t3-t2}ms, total={t3-t0}ms"
  return if ok then 0 else 1