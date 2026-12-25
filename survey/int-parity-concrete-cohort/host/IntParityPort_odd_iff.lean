import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem odd_iff {n:Int} : iOdd n↔n%2=1 :=
  oddIffViaCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.odd_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.odd_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.odd_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.odd_iff
  unless ax.isEmpty do throwError "Axioms in Int.odd_iff: {ax}"
  logInfo "exact zero-axiom: Int.odd_iff"
