import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem units_div_eq_mul (u v:iu) : uDiv u v=uMul u v :=
  unitDivMulCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative u v
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.units_div_eq_mul
  let t ← getConstInfo ``Peanlib.IntUnitPort.units_div_eq_mul
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.units_div_eq_mul"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.units_div_eq_mul
  unless ax.isEmpty do throwError "Axioms in Int.units_div_eq_mul: {ax}"
  logInfo "exact zero-axiom: Int.units_div_eq_mul"
