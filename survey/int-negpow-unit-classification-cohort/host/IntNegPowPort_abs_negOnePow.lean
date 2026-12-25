import IntNegPowSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNegPowPort
open Peanlib.IntNegPow Peanlib.IntUnit Peanlib.IntSqrt Peanlib.IntFib Peanlib.ZModInt
theorem abs_negOnePow (n:Int) : iAbs (uVal (negPow n))=1 :=
  negPowAbsValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative n
end Peanlib.IntNegPowPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_negOnePow
  let t ← getConstInfo ``Peanlib.IntNegPowPort.abs_negOnePow
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.abs_negOnePow"
  let ax ← collectAxioms ``Peanlib.IntNegPowPort.abs_negOnePow
  unless ax.isEmpty do throwError "Axioms in Int.abs_negOnePow: {ax}"
  logInfo "exact zero-axiom: Int.abs_negOnePow"
