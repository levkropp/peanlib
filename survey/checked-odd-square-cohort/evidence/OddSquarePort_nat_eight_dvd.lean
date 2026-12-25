import OddSquareSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem nat_eight_dvd {k:Nat} (hk:natOdd k) : 8∣Nat.pow k 2-1 :=
  natOddSqDvdCF (fun n t h no=>Replay.exportedNegative (fun _ f=>f n t h no)) hk
end Peanlib.CheckedOddSquarePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Nat.eight_dvd_sq_sub_one_of_odd
 let t ← getConstInfo ``Peanlib.CheckedOddSquarePort.nat_eight_dvd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Nat.eight_dvd_sq_sub_one_of_odd"
 let ax ← collectAxioms ``Peanlib.CheckedOddSquarePort.nat_eight_dvd
 unless ax.isEmpty do throwError "Axioms in Nat.eight_dvd_sq_sub_one_of_odd: {ax}"
 logInfo "exact zero-axiom: Nat.eight_dvd_sq_sub_one_of_odd"
