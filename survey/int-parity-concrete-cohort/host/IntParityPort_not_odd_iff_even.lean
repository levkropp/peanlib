import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem not_odd_iff_even {n:Int} : ¬iOdd n↔Even n :=
  evenNotOddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.not_odd_iff_even
  let t ← getConstInfo ``Peanlib.IntParityPort.not_odd_iff_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.not_odd_iff_even"
  let ax ← collectAxioms ``Peanlib.IntParityPort.not_odd_iff_even
  unless ax.isEmpty do throwError "Axioms in Int.not_odd_iff_even: {ax}"
  logInfo "exact zero-axiom: Int.not_odd_iff_even"
