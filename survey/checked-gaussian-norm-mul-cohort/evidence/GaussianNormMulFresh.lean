import GaussianNormMulExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.GaussianNormFresh
theorem rawNormBound (x:GaussianInt) {y:GaussianInt} (hy:y≠0) : x.norm.natAbs≤(x*y).norm.natAbs := Peanlib.GaussianNormMul.normBound x hy
end Peanlib.GaussianNormFresh
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  unless (← collectAxioms `Peanlib.GaussianNormMul.normBound).isEmpty do throwError "saved theorem axioms"
  let source := `GaussianInt.norm_le_norm_mul_left
  let proof := `Peanlib.GaussianNormFresh.rawNormBound
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source used transitively"
    if let some d := env.find? name then
      queue := queue ++ d.type.getUsedConstants
      if let some value := d.value? (allowOpaque := true) then
        queue := queue ++ value.getUsedConstants
  for need in #[`GaussianNormMulReplay.exportedNegative,`GaussianNormMulReplay.verified,`GaussianNormMulReplay.certificate,`GaussianNormMulReplay.target] do
    unless visited.contains need do throwError "actual PA proof lineage missing: {need}"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source dependencies unexpectedly nonempty"
  logInfo m!"direct exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
