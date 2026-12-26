import FaulhaberSignedSumSupport
import FaulCompleteSignedSumFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberSignedSumExact
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberGraph Peanlib.FaulhaberSignedSumSupport
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert SignedSumCert := Peanlib.FaulCompleteSignedSumFormal.exportedNegative
theorem exact : ∀ n:Nat,cleanSumSigned n=cleanSumSignedTarget n := fun n=>exactFromPA (nleft checked) (nright checked) n
end Peanlib.FaulhaberSignedSumExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `sum_bernoulli
  let proof := `Peanlib.FaulhaberSignedSumExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberSignedSumExact.checked
#print axioms Peanlib.FaulhaberSignedSumExact.exact
