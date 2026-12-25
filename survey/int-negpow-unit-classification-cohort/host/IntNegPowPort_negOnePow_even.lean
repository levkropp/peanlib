import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_even (n:Int) (hn:Even n) : negPow n=uOne :=
  negPowEvenCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n hn
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_even
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_even
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_even"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_even
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_even: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_even"
