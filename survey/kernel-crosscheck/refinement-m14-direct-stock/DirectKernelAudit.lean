import SharedFreshWitness
open Lean
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
run_cmd do
  let env ← getEnv
  let some (.thmInfo d) := env.find? ``PAFresh.directProof | throwError "direct theorem missing"
  let t0 ← IO.monoMsNow
  let .ok actual := Kernel.check env {} d.value | throwError "independent kernel proof value failed"
  let t1 ← IO.monoMsNow
  let .ok true := Kernel.isDefEq env {} actual d.type | throwError "independent kernel exact type failed"
  let t2 ← IO.monoMsNow
  unless (← collectAxioms ``PAFresh.directProof).isEmpty do throwError "nonzero axioms"
  logInfo m!"independent actual proof VALUE kernel check={t1-t0}ms, isDefEq={t2-t1}ms; zero axioms"