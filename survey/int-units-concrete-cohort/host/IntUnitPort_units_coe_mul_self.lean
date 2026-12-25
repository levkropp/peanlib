import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem units_coe_mul_self (u:iu) : uVal u*uVal u=1 :=
  unitMulSelfValCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_coe_mul_self
  let t ← getConstInfo ``Peanlib.IntUnitPort.units_coe_mul_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_coe_mul_self"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.units_coe_mul_self
  unless ax.isEmpty do throwError "Axioms in Int.units_coe_mul_self: {ax}"
  logInfo "exact zero-axiom: Int.units_coe_mul_self"
