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
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.NumberTheory.Bernoulli 0) "Bernoulli") "factorization_succ_le_sub_one")
  unless source.toString == "_private.Mathlib.NumberTheory.Bernoulli.0.Bernoulli.factorization_succ_le_sub_one" do throwError "numeric source spelling mismatch"
  let proof := `Peanlib.VonStaudtFactorBound.exact
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo saved) := env.find? proof | throwError "saved theorem missing"
  let seen := reachable env #[proof]
  if seen.contains source then throwError "original source proof occurs transitively"
  for need in #[`Replay.verified,`Replay.certificate,`Replay.target,`Replay.exportedNegative] do
    unless seen.contains need do throwError "actual checked PA lineage missing {need}"
  let mut rawDeps:Array String:=#[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
  unless rawDeps==#["propext","Classical.choice","Quot.sound"] do throwError "unexpected raw source type deps {rawDeps}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem depends on axioms"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual full original source type mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type (.const proof []) (.bvar 0) false) | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.VonStaudtFactorBound.exact
