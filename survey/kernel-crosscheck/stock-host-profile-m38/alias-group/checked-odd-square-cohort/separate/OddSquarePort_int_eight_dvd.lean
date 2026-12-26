import OddSquareSupport
import Lean.Util.CollectAxioms
namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem int_eight_dvd {k:Int} (hk:intOdd k) : (8:Int)∣Int.pow k 2-1 :=
  intOddSqDvdCF (fun n t h no=>Replay.exportedNegative (fun _ f=>f n t h no)) hk
end Peanlib.CheckedOddSquarePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.eight_dvd_sq_sub_one_of_odd
 let t ← getConstInfo ``Peanlib.CheckedOddSquarePort.int_eight_dvd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.eight_dvd_sq_sub_one_of_odd"
 let ax ← collectAxioms ``Peanlib.CheckedOddSquarePort.int_eight_dvd
 unless ax.isEmpty do throwError "Axioms in Int.eight_dvd_sq_sub_one_of_odd: {ax}"
 logInfo "exact zero-axiom: Int.eight_dvd_sq_sub_one_of_odd"
