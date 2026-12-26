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

namespace Peanlib.CheckedOddSquarePort
open Peanlib.CheckedOddSquare
theorem int_sq_mod_four {x:Int} (h:intOdd x) : Int.pow x 2%4=1 :=
  intOddSqModCF (fun n r h=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun f _=>no (f n r h)))) h
end Peanlib.CheckedOddSquarePort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Int.sq_mod_four_eq_one_of_odd
 let t ← getConstInfo ``Peanlib.CheckedOddSquarePort.int_sq_mod_four
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.sq_mod_four_eq_one_of_odd"
 let ax ← collectAxioms ``Peanlib.CheckedOddSquarePort.int_sq_mod_four
 unless ax.isEmpty do throwError "Axioms in Int.sq_mod_four_eq_one_of_odd: {ax}"
 logInfo "exact zero-axiom: Int.sq_mod_four_eq_one_of_odd"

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

