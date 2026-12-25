import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem associated_natAbs (k:Int) : associatedI k (Int.ofNat k.natAbs) :=
  assocNatAbsCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative k
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.associated_natAbs
  let t ← getConstInfo ``Peanlib.IntNormalizePort.associated_natAbs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.associated_natAbs"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.associated_natAbs
  unless ax.isEmpty do throwError "Axioms in Int.associated_natAbs: {ax}"
  logInfo "exact zero-axiom: Int.associated_natAbs"
