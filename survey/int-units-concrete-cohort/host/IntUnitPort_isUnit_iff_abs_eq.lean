import IntUnitSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntUnitPort
open Peanlib.IntUnit Peanlib.IntSqrt
theorem isUnit_iff_abs_eq {x:Int} : iUnit x↔iAbs x=1 :=
  intUnitAbsCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative x
end Peanlib.IntUnitPort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.isUnit_iff_abs_eq
  let t ← getConstInfo ``Peanlib.IntUnitPort.isUnit_iff_abs_eq
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.isUnit_iff_abs_eq"
  let ax ← collectAxioms ``Peanlib.IntUnitPort.isUnit_iff_abs_eq
  unless ax.isEmpty do throwError "Axioms in Int.isUnit_iff_abs_eq: {ax}"
  logInfo "exact zero-axiom: Int.isUnit_iff_abs_eq"
