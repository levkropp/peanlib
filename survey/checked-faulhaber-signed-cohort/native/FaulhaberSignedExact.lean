import FaulhaberNativeExactSupport
import FaulCompleteSignedFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberSignedExact
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeExactSupport
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert FaulhaberCert := Peanlib.FaulCompleteSignedFormal.exportedNegative
theorem exact : ∀ n p:Nat,cleanFaulhaberL n p=cleanFaulhaberR n p := fun n p=>exactFromPA (nleft checked) (nright checked) n p
end Peanlib.FaulhaberSignedExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `sum_range_pow
  let proof := `Peanlib.FaulhaberSignedExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberSignedExact.checked
#print axioms Peanlib.FaulhaberSignedExact.exact
