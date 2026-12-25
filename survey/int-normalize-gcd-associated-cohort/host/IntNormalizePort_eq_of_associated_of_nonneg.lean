import IntNormalizeSupport
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
namespace Peanlib.IntNormalizePort
open Peanlib.IntNormalize Peanlib.IntUnit Peanlib.IntSqrt
theorem eq_of_associated_of_nonneg {a b:Int} (h:associatedI a b) (ha:0≤a) (hb:0≤b) : a=b :=
  assocNonnegEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative h ha hb
end Peanlib.IntNormalizePort

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_of_associated_of_nonneg
  let t ← getConstInfo ``Peanlib.IntNormalizePort.eq_of_associated_of_nonneg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Int.eq_of_associated_of_nonneg"
  let ax ← collectAxioms ``Peanlib.IntNormalizePort.eq_of_associated_of_nonneg
  unless ax.isEmpty do throwError "Axioms in Int.eq_of_associated_of_nonneg: {ax}"
  logInfo "exact zero-axiom: Int.eq_of_associated_of_nonneg"
