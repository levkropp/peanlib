import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem two_mul_ediv_two_of_even {n:Int} : Even n→2*(n/2)=n :=
  evenQuotCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_mul_ediv_two_of_even
  let t ← getConstInfo ``Peanlib.IntParityPort.two_mul_ediv_two_of_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.two_mul_ediv_two_of_even"
  let ax ← collectAxioms ``Peanlib.IntParityPort.two_mul_ediv_two_of_even
  unless ax.isEmpty do throwError "Axioms in Int.two_mul_ediv_two_of_even: {ax}"
  logInfo "exact zero-axiom: Int.two_mul_ediv_two_of_even"
