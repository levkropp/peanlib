import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem val_neg_zero {n:Int} : (-n).natAbs=n.natAbs :=
  negMagCF (fun a b=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ k=>k (fun h _=>no (h a b))))) n
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZMod.val_neg'
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.val_neg_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_neg'"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.val_neg_zero
 unless ax.isEmpty do throwError "Axioms in ZMod.val_neg': {ax}"
 logInfo "exact zero-axiom: ZMod.val_neg'"
