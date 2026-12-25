import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem normalize_of_nonneg {z:Int} (h:0≤z) : normalizeI z=z :=
  normNonnegCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative h
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.normalize_of_nonneg
  let t ← getConstInfo ``Peanlib.IntNormalizePort.normalize_of_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.normalize_of_nonneg"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.normalize_of_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.normalize_of_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.normalize_of_nonneg"
