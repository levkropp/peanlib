import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem natAbs_le_self_sq (a:Int) : Int.ofNat a.natAbs≤Int.pow a 2 :=
  magSquareLeCF (fun n no=>Replay.exportedNegative (fun _ k=>k (fun _ j=>j (fun _ h=>h n no)))) a
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.natAbs_le_self_sq
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.natAbs_le_self_sq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_le_self_sq"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.natAbs_le_self_sq
 unless ax.isEmpty do throwError "Axioms in Int.natAbs_le_self_sq: {ax}"
 logInfo "exact zero-axiom: Int.natAbs_le_self_sq"
