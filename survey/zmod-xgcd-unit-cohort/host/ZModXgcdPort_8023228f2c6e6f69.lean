import ZModXgcdSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zxgcd_auto_zmod_inv_zero : ∀ (n:Nat), zinv n (zzero n)=zzero n := by
  exact zinvZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zxgcd_auto_zmod_coe_int_isunit_iff_iscoprime : ∀ (a:Int) (n:Nat), zunit n (zint n a)↔icoprimeX (n:Int) a := by
  intro a n
  exact (zunitIntCoprimeCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n a).trans (icoprimeCommXCF a (n:Int))
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.inv_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.inv_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_inv_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.inv_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.inv_zero"
  let s ← getConstInfo ``ZMod.coe_int_isUnit_iff_isCoprime
  let t ← getConstInfo ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_isunit_iff_iscoprime
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_int_isUnit_iff_isCoprime"
  let ax ← collectAxioms ``Peanlib.ZModInt.zxgcd_auto_zmod_coe_int_isunit_iff_iscoprime
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_int_isUnit_iff_isCoprime: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_int_isUnit_iff_isCoprime"
