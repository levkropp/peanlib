import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem val_one_zero : (Int.ofNat 1).natAbs=1 :=
  (Decidable.byContradiction (fun no=>Replay.exportedNegative (fun h _=>no h)))
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZMod.val_one'
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.val_one_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_one'"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.val_one_zero
 unless ax.isEmpty do throwError "Axioms in ZMod.val_one': {ax}"
 logInfo "exact zero-axiom: ZMod.val_one'"
