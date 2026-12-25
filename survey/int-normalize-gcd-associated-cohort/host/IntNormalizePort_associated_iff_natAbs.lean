import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem associated_iff_natAbs {a b:Int} : associatedI a b↔a.natAbs=b.natAbs :=
  (associatedMagEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative a b).symm
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.associated_iff_natAbs
  let t ← getConstInfo ``Peanlib.IntNormalizePort.associated_iff_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.associated_iff_natAbs"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.associated_iff_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.associated_iff_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.associated_iff_natAbs"
