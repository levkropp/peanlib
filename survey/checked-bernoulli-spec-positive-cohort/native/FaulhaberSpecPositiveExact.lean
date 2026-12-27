import FaulhaberBernSpecSupport
import FaulCompleteSpecPositiveFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberSpecPositiveExact
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberBernSpecSupport Peanlib.RatCoreBridge Peanlib.FaulhaberGraph
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert PositiveSpecCert := Peanlib.FaulCompleteSpecPositiveFormal.exportedNegative
theorem spec : ∀ n:Nat,cleanSpecPrime n=rnat 1 := fun n=>exactPositive (nleft checked) (nright checked) n
theorem anti : ∀ n:Nat,cleanAntiPrime n=rnat 1 := fun n=>exactAntiPositive (nleft checked) (nright checked) n
end Peanlib.FaulhaberSpecPositiveExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`bernoulli'_spec,`Peanlib.FaulhaberSpecPositiveExact.spec),(`bernoulli'_spec',`Peanlib.FaulhaberSpecPositiveExact.anti)]
  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberSpecPositiveExact.checked
#print axioms Peanlib.FaulhaberSpecPositiveExact.spec
#print axioms Peanlib.FaulhaberSpecPositiveExact.anti
