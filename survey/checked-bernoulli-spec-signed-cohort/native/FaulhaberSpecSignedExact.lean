import FaulhaberBernSpecSupport
import FaulCompleteSpecSignedFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberSpecSignedExact
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberBernSpecSupport Peanlib.RatCoreBridge Peanlib.FaulhaberGraph
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert SignedSpecCert := Peanlib.FaulCompleteSpecSignedFormal.exportedNegative
theorem exact : ∀ n:Nat,cleanAntiSigned n=cleanAntiSignedTarget n := fun n=>exactAntiSigned (nleft checked) (nright checked) n
end Peanlib.FaulhaberSpecSignedExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := #[(`bernoulli_spec',`Peanlib.FaulhaberSpecSignedExact.exact)]
  for (source,proof) in pairs do
    let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
    let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
    let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
    unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
    logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberSpecSignedExact.checked
#print axioms Peanlib.FaulhaberSpecSignedExact.exact
