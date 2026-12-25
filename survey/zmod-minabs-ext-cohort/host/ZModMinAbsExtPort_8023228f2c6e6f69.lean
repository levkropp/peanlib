import ZModMinAbsExtSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zminext_auto_zmod_valminabs_def_pos : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (x:ZMod n), zmin n x=if x.val≤n/2 then Int.ofNat x.val else Int.ofNat x.val-(n:Int) := by
  intro n h x
  exact zminPosAnyPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) x

theorem zminext_auto_zmod_eq_neg_of_valminabs_eq_neg_valminabs : ∀ (n:Nat) (a b:ZMod n), zmin n a= -zmin n b→a=zneg n b := by
  exact zminEqNegCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zminext_auto_zmod_val_eq_ite_valminabs : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), Int.ofNat a.val=zmin n a+Int.ofNat (if a.val≤n/2 then 0 else n) := by
  intro n h a
  exact valEqIteMinPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.valMinAbs_def_pos
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_def_pos
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_def_pos"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_def_pos
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_def_pos: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_def_pos"
  let s ← getConstInfo ``ZMod.eq_neg_of_valMinAbs_eq_neg_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_eq_neg_of_valminabs_eq_neg_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.eq_neg_of_valMinAbs_eq_neg_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_eq_neg_of_valminabs_eq_neg_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.eq_neg_of_valMinAbs_eq_neg_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.eq_neg_of_valMinAbs_eq_neg_valMinAbs"
  let s ← getConstInfo ``ZMod.val_eq_ite_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_val_eq_ite_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.val_eq_ite_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_val_eq_ite_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.val_eq_ite_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.val_eq_ite_valMinAbs"
