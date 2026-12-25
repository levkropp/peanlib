import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem even_iff {n:Int} : Even n↔n%2=0 :=
  evenIffViaCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.even_iff
  let t ← getConstInfo ``Peanlib.IntParityPort.even_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.even_iff"
  let ax ← collectAxioms ``Peanlib.IntParityPort.even_iff
  unless ax.isEmpty do throwError "Axioms in Int.even_iff: {ax}"
  logInfo "exact zero-axiom: Int.even_iff"
