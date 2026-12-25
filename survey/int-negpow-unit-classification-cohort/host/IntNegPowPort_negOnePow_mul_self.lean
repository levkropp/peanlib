import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_mul_self (n:Int) : negPow (n*n)=negPow n :=
  negPowMulSelfCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_mul_self
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_mul_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_mul_self"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_mul_self
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_mul_self: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_mul_self"
