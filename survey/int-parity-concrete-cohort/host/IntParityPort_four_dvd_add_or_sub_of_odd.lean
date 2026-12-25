import IntParityFourSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParityFour Peanlib.IntParity Peanlib.IntFib
theorem four_dvd_add_or_sub_of_odd {a b:Int} (ha:iOdd a) (hb:iOdd b) : (4:Int)∣a+b∨(4:Int)∣a-b :=
  fourDvdAddOrSubCF Replay_parity_auto_b08834f2b77d044a.exportedNegative ha hb
end Peanlib.IntParityPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.four_dvd_add_or_sub_of_odd
  let t ← getConstInfo ``Peanlib.IntParityPort.four_dvd_add_or_sub_of_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.four_dvd_add_or_sub_of_odd"
  let ax ← collectAxioms ``Peanlib.IntParityPort.four_dvd_add_or_sub_of_odd
  unless ax.isEmpty do throwError "Axioms in Int.four_dvd_add_or_sub_of_odd: {ax}"
  logInfo "exact zero-axiom: Int.four_dvd_add_or_sub_of_odd"
