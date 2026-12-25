import ZModMinAbsSupport
import Mathlib.Data.Int.Lemmas
import ZModMinAbsReplay_f6039f2ff7e9e3b0
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zmin_auto_zmod_valminabs_nonneg_iff : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), 0≤zmin n a↔a.val≤n/2 := by
  intro n h a
  exact zminNonnegPACF Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zmin_auto_zmod_natabs_valminabs_le : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), (zmin n a).natAbs≤n/2 := by
  intro n h a
  exact zminAbsBoundCF Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zmin_auto_zmod_valminabs_natabs_eq_min : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), (zmin n a).natAbs=Nat.min a.val (n-a.val) := by
  intro n h a
  exact zminAbsMinCF Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a

theorem zmin_auto_zmod_valminabs_natcast_eq_self : ∀ (n a:Nat) [h : @NeZero Nat ⟨0⟩ n], zmin n (zcast n a)=Int.ofNat a↔a≤n/2 := by
  intro n a h
  exact zminNatEqSelfCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative n a (@NeZero.ne Nat ⟨0⟩ n h)

theorem zmin_auto_zmod_valminabs_mem_ioc : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), -(n:Int)<zmin n a*2 ∧ zmin n a*2≤(n:Int) := by
  intro n h a
  exact zminRangeCF Replay_zminbound_auto_f6039f2ff7e9e3b0.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.valMinAbs_nonneg_iff
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_nonneg_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_nonneg_iff"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_nonneg_iff
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_nonneg_iff: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_nonneg_iff"
  let s ← getConstInfo ``ZMod.natAbs_valMinAbs_le
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_natabs_valminabs_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natAbs_valMinAbs_le"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_natabs_valminabs_le
  unless ax.isEmpty do throwError "Axioms in ZMod.natAbs_valMinAbs_le: {ax}"
  logInfo "exact zero-axiom: ZMod.natAbs_valMinAbs_le"
  let s ← getConstInfo ``ZMod.valMinAbs_natAbs_eq_min
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natabs_eq_min
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_natAbs_eq_min"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natabs_eq_min
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_natAbs_eq_min: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_natAbs_eq_min"
  let s ← getConstInfo ``ZMod.valMinAbs_natCast_eq_self
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_eq_self
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_natCast_eq_self"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_eq_self
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_natCast_eq_self: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_natCast_eq_self"
  let s ← getConstInfo ``ZMod.valMinAbs_mem_Ioc
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_mem_ioc
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_mem_Ioc"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_mem_ioc
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_mem_Ioc: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_mem_Ioc"
