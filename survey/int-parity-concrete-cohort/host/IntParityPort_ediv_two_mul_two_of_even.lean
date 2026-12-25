import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem ediv_two_mul_two_of_even {n:Int} : Even n→n/2*2=n :=
  evenQuotRevCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ediv_two_mul_two_of_even
  let t ← getConstInfo ``Peanlib.IntParityPort.ediv_two_mul_two_of_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.ediv_two_mul_two_of_even"
  let ax ← collectAxioms ``Peanlib.IntParityPort.ediv_two_mul_two_of_even
  unless ax.isEmpty do throwError "Axioms in Int.ediv_two_mul_two_of_even: {ax}"
  logInfo "exact zero-axiom: Int.ediv_two_mul_two_of_even"
