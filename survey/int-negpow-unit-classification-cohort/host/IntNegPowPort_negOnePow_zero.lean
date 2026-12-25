import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_zero : negPow 0=uOne :=
  negPowZeroCF Replay_parity_auto_b08834f2b77d044a.exportedNegative
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_zero
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_zero"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_zero
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_zero: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_zero"
