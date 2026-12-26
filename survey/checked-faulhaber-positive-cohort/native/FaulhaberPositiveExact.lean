import FaulhaberPositiveNative
import FaulCompletePositiveFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberPositiveExact
open Peanlib.BernGraph Peanlib.BernInterpret Peanlib.FaulhaberGraph Peanlib.FaulhaberPositiveNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert PositiveCert := Peanlib.FaulCompletePositiveFormal.exportedNegative
theorem exact : ∀ n p:Nat,cleanIcoL n p=cleanIcoR n p := fun n p=>exactFromPositivePA (nleft checked) (nright checked) n p
end Peanlib.FaulhaberPositiveExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `sum_Ico_pow
  let proof := `Peanlib.FaulhaberPositiveExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberPositiveExact.checked
#print axioms Peanlib.FaulhaberPositiveExact.exact
