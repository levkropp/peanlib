import IntNegPowSupport
import ParityReplay_b08834f2b77d044a
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem negOnePow_sub (a b:Int) : negPow (a-b)=uMul (negPow a) (negPow b) :=
  negPowSubCF Replay_parity_auto_b08834f2b77d044a.exportedNegative a b
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.negOnePow_sub
  let t ← getConstInfo ``Peanlib.IntNegPowPort.negOnePow_sub
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.negOnePow_sub"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.negOnePow_sub
  unless ax.isEmpty do throwError "Axioms in Int.negOnePow_sub: {ax}"
  logInfo "exact zero-axiom: Int.negOnePow_sub"
