import MagnitudeSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedMagnitudePort
open Peanlib.CheckedMagnitude
theorem val_mul_zero {m n:Int} : (m*n).natAbs=m.natAbs*n.natAbs :=
  mulMagCF (fun a b c d=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ k=>k (fun _ j=>j (fun h _=>no (h a b c d)))))) m n
end Peanlib.CheckedMagnitudePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``ZMod.val_mul'
 let t ← getConstInfo ``Peanlib.CheckedMagnitudePort.val_mul_zero
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_mul'"
 let ax ← collectAxioms ``Peanlib.CheckedMagnitudePort.val_mul_zero
 unless ax.isEmpty do throwError "Axioms in ZMod.val_mul': {ax}"
 logInfo "exact zero-axiom: ZMod.val_mul'"
