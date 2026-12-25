import ZModMinAbsExtSupport
import Mathlib.Data.Int.Lemmas
import ZModMinAbsReplay_f6039f2ff7e9e3b0
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zminext_auto_zmod_valminabs_mul_two_eq_iff : ∀ (n:Nat) (a:ZMod n), zmin n a*2=(n:Int)↔2*a.val=n := by
  exact zminDoubleEqCF Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative

theorem zminext_auto_zmod_valminabs_spec : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (x:ZMod n) (y:Int), zmin n x=y↔x=zint n y ∧ (-(n:Int)<y*2 ∧ y*2≤(n:Int)) := by
  intro n h x y
  exact zminSpecCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) x y

theorem zminext_auto_zmod_valminabs_neg_of_ne_half : ∀ (n:Nat) (a:ZMod n), 2*a.val≠n→zmin n (zneg n a)= -zmin n a := by
  exact intNegNonHalfCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative

theorem zminext_auto_zmod_natabs_valminabs_neg : ∀ (n:Nat) (a:ZMod n), (zmin n (zneg n a)).natAbs=(zmin n a).natAbs := by
  exact zminAbsNegCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative

theorem zminext_auto_zmod_natabs_valminabs_eq_natabs_valminabs : ∀ (n:Nat) (a b:ZMod n), (zmin n a).natAbs=(zmin n b).natAbs↔a=b∨a=zneg n b := by
  exact zminAbsEqSignCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative

theorem zminext_auto_zmod_abs_valminabs_eq_abs_valminabs : ∀ (n:Nat) (a b:ZMod n), iabsCF (zmin n a)=iabsCF (zmin n b)↔a=b∨a=zneg n b := by
  exact zminAbsEqCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative

theorem zminext_auto_zmod_natabs_valminabs_add_le : ∀ (n:Nat) (a b:ZMod n), (zmin n (zadd n a b)).natAbs≤(zmin n a+zmin n b).natAbs := by
  exact zminSumBoundCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.valMinAbs_mul_two_eq_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_mul_two_eq_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_mul_two_eq_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_mul_two_eq_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_mul_two_eq_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_mul_two_eq_iff"
  let s ← getConstInfo ``ZMod.valMinAbs_spec
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_spec
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_spec"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_spec
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_spec: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_spec"
  let s ← getConstInfo ``ZMod.valMinAbs_neg_of_ne_half
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_neg_of_ne_half
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_neg_of_ne_half"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_valminabs_neg_of_ne_half
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_neg_of_ne_half: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_neg_of_ne_half"
  let s ← getConstInfo ``ZMod.natAbs_valMinAbs_neg
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_neg
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_valMinAbs_neg"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_neg
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_valMinAbs_neg: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_valMinAbs_neg"
  let s ← getConstInfo ``ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_eq_natabs_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_eq_natabs_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs"
  let s ← getConstInfo ``ZMod.abs_valMinAbs_eq_abs_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_abs_valminabs_eq_abs_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.abs_valMinAbs_eq_abs_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_abs_valminabs_eq_abs_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.abs_valMinAbs_eq_abs_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.abs_valMinAbs_eq_abs_valMinAbs"
  let s ← getConstInfo ``ZMod.natAbs_valMinAbs_add_le
  let t ← getConstInfo ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_add_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_valMinAbs_add_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zminext_auto_zmod_natabs_valminabs_add_le
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_valMinAbs_add_le: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_valMinAbs_add_le"
