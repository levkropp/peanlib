import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem natAbs_abs (a:Int) : (absClean a).natAbs=a.natAbs :=
  absMagCF (fun a b=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ k=>k (fun h _=>no (h a b))))) a
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.natAbs_abs
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.natAbs_abs
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.natAbs_abs"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.natAbs_abs
 unless ax.isEmpty do throwError "Axioms in Int.natAbs_abs: {ax}"
 logInfo "exact zero-axiom: Int.natAbs_abs"
