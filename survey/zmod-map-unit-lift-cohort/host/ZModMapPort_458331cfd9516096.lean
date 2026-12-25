import ZModMapSupport
import Mathlib.Data.Int.Lemmas
import ZModXgcdReplay_458331cfd9516096
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zmap_auto_zmod_unitsmap_surjective : ∀ (n m:Nat) [h : @NeZero Nat ⟨0⟩ m] (hdiv:n∣m) (u:zunits n),∃ v:zunits m,zunitsMap Replay_divext_auto_8023228f2c6e6f69.exportedNegative m n hdiv v=u := by
  intro n m h hdiv u
  exact zunitsMapSurjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative m n (@NeZero.ne Nat ⟨0⟩ m h) hdiv u

theorem zmap_auto_zmod_eq_unit_mul_divisor : ∀ (n:Nat) (a:ZMod n),∃ d:Nat,d∣n∧∃ u:ZMod n,zunit n u∧a=zmul n u (zcast n d) := by
  exact zmodUnitMulDivisorCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.unitsMap_surjective
  let t ← getConstInfo ``Peanlib.ZModInt.zmap_auto_zmod_unitsmap_surjective
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.unitsMap_surjective"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmap_auto_zmod_unitsmap_surjective
  unless ax.isEmpty do throwError "Axioms in ZMod.unitsMap_surjective: {ax}"
  logInfo "exact zero-axiom: ZMod.unitsMap_surjective"
  let s ← getConstInfo ``ZMod.eq_unit_mul_divisor
  let t ← getConstInfo ``Peanlib.ZModInt.zmap_auto_zmod_eq_unit_mul_divisor
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.eq_unit_mul_divisor"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmap_auto_zmod_eq_unit_mul_divisor
  unless ax.isEmpty do throwError "Axioms in ZMod.eq_unit_mul_divisor: {ax}"
  logInfo "exact zero-axiom: ZMod.eq_unit_mul_divisor"
