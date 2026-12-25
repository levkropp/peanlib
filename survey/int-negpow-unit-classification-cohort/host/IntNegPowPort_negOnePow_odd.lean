import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_odd (n:Int) (hn:iOdd n) : negPow n=uNegOne :=
  negPowOddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n hn
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_odd
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_odd
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_odd"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_odd
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_odd: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_odd"
