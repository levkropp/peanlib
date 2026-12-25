import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_succ (n:Int) : negPow (n+1)=uNeg (negPow n) :=
  negPowSuccCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_succ
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_succ
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_succ"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_succ
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_succ: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_succ"
