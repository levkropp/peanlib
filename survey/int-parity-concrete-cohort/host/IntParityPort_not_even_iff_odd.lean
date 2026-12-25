import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem not_even_iff_odd {n:Int} : ¬Even n↔iOdd n :=
  oddNotEvenIffCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.not_even_iff_odd
  let t ← getConstInfo ``Peanlib.IntParityPort.not_even_iff_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.not_even_iff_odd"
  let ax ← collectAxioms ``Peanlib.IntParityPort.not_even_iff_odd
  unless ax.isEmpty do throwError "Axioms in Int.not_even_iff_odd: {ax}"
  logInfo "exact zero-axiom: Int.not_even_iff_odd"
