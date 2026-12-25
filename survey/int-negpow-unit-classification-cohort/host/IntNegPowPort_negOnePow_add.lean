import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_add (n₁ n₂:Int) : negPow (n₁+n₂)=uMul (negPow n₁) (negPow n₂) :=
  negPowAddCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n₁ n₂
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_add
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_add"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_add
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_add: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_add"
