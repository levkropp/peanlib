import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem abs_eq_normalize (z:Int) : iAbs z=normalizeI z :=
  normAbsCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative z
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.abs_eq_normalize
  let t ← getConstInfo ``Peanlib.IntNormalizePort.abs_eq_normalize
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.abs_eq_normalize"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.abs_eq_normalize
  unless ax.isEmpty do throwError "Axioms in Int.abs_eq_normalize: {ax}"
  logInfo "exact zero-axiom: Int.abs_eq_normalize"
