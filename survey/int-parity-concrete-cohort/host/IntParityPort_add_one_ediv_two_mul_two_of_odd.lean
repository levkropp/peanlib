import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem add_one_ediv_two_mul_two_of_odd {n:Int} : iOdd n→1+n/2*2=n :=
  oddQuotAddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.add_one_ediv_two_mul_two_of_odd
  let t ← getConstInfo ``Peanlib.IntParityPort.add_one_ediv_two_mul_two_of_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.add_one_ediv_two_mul_two_of_odd"
  let ax ← collectAxioms ``Peanlib.IntParityPort.add_one_ediv_two_mul_two_of_odd
  unless ax.isEmpty do throwError "Axioms in Int.add_one_ediv_two_mul_two_of_odd: {ax}"
  logInfo "exact zero-axiom: Int.add_one_ediv_two_mul_two_of_odd"
