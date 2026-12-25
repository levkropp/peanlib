import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem le_self_sq (b:Int) : b≤Int.pow b 2 :=
  squareLeCF (fun n no=>Replay.exportedNegative (fun _ k=>k (fun _ j=>j (fun _ h=>h n no)))) b
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.le_self_sq
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.le_self_sq
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.le_self_sq"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.le_self_sq
 unless ax.isEmpty do throwError "Axioms in Int.le_self_sq: {ax}"
 logInfo "exact zero-axiom: Int.le_self_sq"
