import IntParitySupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntParityPort
open Peanlib.IntParity Peanlib.IntFib
theorem not_odd_zero : ¬iOdd (0:Int) :=
  notOddZeroCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntParityPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.not_odd_zero
  let t ← getConstInfo ``Peanlib.IntParityPort.not_odd_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.not_odd_zero"
  let ax ← collectAxioms ``Peanlib.IntParityPort.not_odd_zero
  unless ax.isEmpty do throwError "Axioms in Int.not_odd_zero: {ax}"
  logInfo "exact zero-axiom: Int.not_odd_zero"
