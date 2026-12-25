import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem ediv_two_mul_two_add_one_of_odd {n:Int} : iOdd n→n/2*2+1=n :=
  oddQuotRevCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ediv_two_mul_two_add_one_of_odd
  let t ← getConstInfo ``Peanlib.IntParityPort.ediv_two_mul_two_add_one_of_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ediv_two_mul_two_add_one_of_odd"
  let ax ← collectAxioms ``Peanlib.IntParityPort.ediv_two_mul_two_add_one_of_odd
  unless ax.isEmpty do throwError "Axioms in Int.ediv_two_mul_two_add_one_of_odd: {ax}"
  logInfo "exact zero-axiom: Int.ediv_two_mul_two_add_one_of_odd"
