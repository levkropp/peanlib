import OddSquareSupport
import Lean.Util.CollectAxioms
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
