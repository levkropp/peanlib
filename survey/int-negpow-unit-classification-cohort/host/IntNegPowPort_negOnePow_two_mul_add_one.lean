import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_two_mul_add_one (n:Int) : negPow (2*n+1)=uNegOne :=
  negPowOddFormCF Replay_parity_auto_b08834f2b77d044a.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_two_mul_add_one
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_two_mul_add_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_two_mul_add_one"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_two_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_two_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_two_mul_add_one"
