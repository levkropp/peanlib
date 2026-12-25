import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem not_odd_iff {n:Int} : ¬iOdd n↔n%2=0 :=
  (evenNotOddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n).trans (evenIffViaCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n)
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.not_odd_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.not_odd_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.not_odd_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.not_odd_iff
  unless ax.isEmpty do throwError "Axioms in Int.not_odd_iff: {ax}"
  logInfo "exact zero-axiom: Int.not_odd_iff"
