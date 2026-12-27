import FaulhaberDoubleSignSupport
import FaulCompleteDoubleSignFormal
import Lean.Util.CollectAxioms
namespace Peanlib.FaulhaberDoubleSignExact
open Peanlib.FaulhaberDoubleSignSupport Peanlib.BernoulliMirror Peanlib.BernGraph Peanlib.BernInterpret Peanlib.BernRational Peanlib.FaulhaberGraph Peanlib.RatCoreBridge
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
theorem checked : NC Cert DoubleSignCert := Peanlib.FaulCompleteDoubleSignFormal.exportedNegative
theorem exact : ∀ n:Nat,cleanBern n=doubleSignRhs n := fun n=>exactFromPA (nleft checked) (nright checked) n
end Peanlib.FaulhaberDoubleSignExact
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `bernoulli'_eq_bernoulli
  let proof := `Peanlib.FaulhaberDoubleSignExact.exact
  let some (.thmInfo raw) := env.find? source | throwError "missing actual source"
  let some (.thmInfo saved) := env.find? proof | throwError "missing saved"
  let .ok true := Kernel.isDefEq env {} raw.type saved.type | throwError "actual original type mismatch"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof axioms"
  logInfo m!"exact original type: {source}"
#print axioms Peanlib.FaulhaberDoubleSignExact.checked
#print axioms Peanlib.FaulhaberDoubleSignExact.exact
