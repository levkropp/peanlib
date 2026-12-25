import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem nonneg_of_normalize_eq_self {z:Int} (h:normalizeI z=z) : 0≤z :=
  nonnegNormCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative h
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.nonneg_of_normalize_eq_self
  let t ← getConstInfo ``Peanlib.IntNormalizePort.nonneg_of_normalize_eq_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.nonneg_of_normalize_eq_self"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.nonneg_of_normalize_eq_self
  unless ax.isEmpty do throwError "Axioms in Int.nonneg_of_normalize_eq_self: {ax}"
  logInfo "exact zero-axiom: Int.nonneg_of_normalize_eq_self"
