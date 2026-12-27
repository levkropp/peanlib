import Exact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def reachable (env : Environment) (roots : Array Name) : Std.HashSet Name := Id.run do
  let mut queue := roots
  let mut seen : Std.HashSet Name := {}
  while queue.size > 0 do
    let n := queue.back!
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some c := env.find? n then
      queue := queue ++ c.type.getUsedConstants
      if let some v := c.value? (allowOpaque := true) then queue := queue ++ v.getUsedConstants
  return seen
#check @Zsqrtd.instNoZeroDivisorsCastInt
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Zsqrtd.instNoZeroDivisorsCastInt
  let proof := `Peanlib.QuadDomainClass.exactNoZeroDivisors
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo saved) := env.find? proof | throwError "saved theorem missing"
  let seen := reachable env #[proof]
  if seen.contains source then throwError "original source proof occurs transitively"
  for need in #[`Replay.verified,`Replay.certificate,`Replay.target,`Replay.exportedNegative] do
    unless seen.contains need do throwError "actual checked PA lineage missing {need}"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  unless rawDeps.isEmpty do throwError "raw source type has dependencies {rawDeps}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axes"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original source type mismatch"
  let checked := `Peanlib.QuadDomainClass.rawChecked
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := .const proof []})
  unless (← collectAxioms checked).isEmpty do throwError "raw exact declaration axes"
  IO.println s!"raw exact zero-axiom: {source}; source type dependencies: {rawDeps}; opaque transitive source absent; actual PA export reached; visited {seen.size}"
#print axioms Peanlib.QuadDomainClass.exactNoZeroDivisors
#print axioms Peanlib.QuadDomainClass.rawChecked
