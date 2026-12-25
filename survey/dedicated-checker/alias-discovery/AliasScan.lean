import Mathlib
open Lean Elab Command
namespace Peanlib.AliasDiscovery
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option genInjectivity false

/-- This is an untrusted discovery fingerprint only. Erase binder names
and binder-info flags; the actual Lean kernel comparison is separate. -/
partial def canonical : Expr → Expr
  | .forallE _ d b _ => .forallE .anonymous (canonical d) (canonical b) .default
  | .lam _ d b _ => .lam .anonymous (canonical d) (canonical b) .default
  | .letE _ t v b _ => .letE .anonymous (canonical t) (canonical v) (canonical b) false
  | .app f a => .app (canonical f) (canonical a)
  | .mdata _ e => canonical e
  | .proj n i e => .proj n i (canonical e)
  | e => e

run_cmd do
  let env ← getEnv
  let inDir ← IO.getEnv "PEANLIB_ALIAS_DIR"
  let some dir := inDir | throwError "PEANLIB_ALIAS_DIR required"
  let seedContent ← IO.FS.readFile (System.FilePath.mk dir / "seeds.json")
  let allContent ← IO.FS.readFile (System.FilePath.mk dir / "universe.json")
  let .ok seedStrings := (Json.parse seedContent).bind (fromJson? (α := Array String)) | throwError "invalid seed JSON"
  let .ok allStrings := (Json.parse allContent).bind (fromJson? (α := Array String)) | throwError "invalid source JSON"
  let mut seen : Std.HashSet Name := {}
  let mut map : Std.HashMap Expr (Array Name) := {}
  let mut missingSeeds : Nat := 0
  for name in seedStrings do
    let n := name.toName
    seen := seen.insert n
    match env.find? n with
    | some (.thmInfo info) =>
      let key := canonical info.type
      let prior := map[key]?.getD #[]
      map := map.insert key (prior.push n)
    | _ => missingSeeds := missingSeeds + 1
  let mut inspected : Nat := 0
  let mut missing : Nat := 0
  let mut candidates : Array Json := #[]
  for name in allStrings do
    let n := name.toName
    if seen.contains n then continue
    let some (.thmInfo info) := env.find? n | missing := missing + 1; continue
    inspected := inspected + 1
    let some peers := map[canonical info.type]? | continue
    let mut matched : Array String := #[]
    for peer in peers do
      let some (.thmInfo raw) := env.find? peer | continue
      match Kernel.isDefEq env {} info.type raw.type with
      | .ok true => matched := matched.push peer.toString
      | _ => pure ()
    if !matched.isEmpty then
      candidates := candidates.push (Json.mkObj [("source",toJson name),("peers",toJson matched)])
  let result := Json.mkObj [("seedCount",toJson seedStrings.size),("missingSeeds",toJson missingSeeds),
    ("inspected",toJson inspected),("missing",toJson missing),("candidates",.arr candidates)]
  IO.FS.writeFile (System.FilePath.mk dir / "aliases.json") result.pretty
  logInfo m!"{seedStrings.size} known exact seeds, {missingSeeds} missing, {inspected} uncredited indexed types, {missing} missing, {candidates.size} exact raw type alias candidates"
end Peanlib.AliasDiscovery

