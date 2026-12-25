import ZModMinAbsSupport
import Mathlib.Data.Int.Lemmas
import ExtReplay_8023228f2c6e6f69
import Lean.Util.CollectAxioms
namespace Peanlib.ZModInt
open Peanlib.ZModBridge Peanlib.ZModExtBridge
theorem zmin_auto_zmod_valminabs_def_zero : ∀ (x:ZMod 0), zmin 0 x=x := by
  intro x
  exact zminCoerceCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative 0 x

theorem zmin_auto_zmod_coe_valminabs : ∀ (n:Nat) (x:ZMod n), zint n (zmin n x)=x := by
  exact zminCoerceCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmin_auto_zmod_injective_valminabs : ∀ (n:Nat) (a b:ZMod n), zmin n a=zmin n b→a=b := by
  intro n a b h
  exact zminInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n h

theorem zmin_auto_zmod_valminabs_inj : ∀ (n:Nat) (a b:ZMod n), zmin n a=zmin n b↔a=b := by
  intro n a b
  exact ⟨zminInjectiveCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n,congrArg (zmin n)⟩

theorem zmin_auto_zmod_valminabs_zero : ∀ (n:Nat), zmin n (zzero n)=0 := by
  exact zminZeroPACF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmin_auto_zmod_valminabs_eq_zero : ∀ (n:Nat) (a:ZMod n), zmin n a=0↔a=zzero n := by
  exact zminEqZeroCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmin_auto_zmod_valminabs_natcast_of_le_half : ∀ (n a:Nat), a≤n/2 → zmin n (zcast n a)=Int.ofNat a := by
  exact zminNatLeHalfCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmin_auto_zmod_valminabs_natcast_of_half_lt : ∀ (n a:Nat), n/2<a → a<n → zmin n (zcast n a)=Int.ofNat a-(n:Int) := by
  exact zminNatHalfLtCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative

theorem zmin_auto_zmod_natcast_natabs_valminabs : ∀ (n:Nat) [h : @NeZero Nat ⟨0⟩ n] (a:ZMod n), zcast n (zmin n a).natAbs=(if a.val≤n/2 then a else zneg n a) := by
  intro n h a
  exact zminAbsCastCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative n (@NeZero.ne Nat ⟨0⟩ n h) a
end Peanlib.ZModInt

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ZMod.valMinAbs_def_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_def_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_def_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_def_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_def_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_def_zero"
  let s ← getConstInfo ``ZMod.coe_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_coe_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.coe_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_coe_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.coe_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.coe_valMinAbs"
  let s ← getConstInfo ``ZMod.injective_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_injective_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.injective_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_injective_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.injective_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.injective_valMinAbs"
  let s ← getConstInfo ``ZMod.valMinAbs_inj
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_inj
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_inj"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_inj
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_inj: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_inj"
  let s ← getConstInfo ``ZMod.valMinAbs_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_zero"
  let s ← getConstInfo ``ZMod.valMinAbs_eq_zero
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_eq_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_eq_zero"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_eq_zero
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_eq_zero: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_eq_zero"
  let s ← getConstInfo ``ZMod.valMinAbs_natCast_of_le_half
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_of_le_half
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_natCast_of_le_half"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_of_le_half
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_natCast_of_le_half: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_natCast_of_le_half"
  let s ← getConstInfo ``ZMod.valMinAbs_natCast_of_half_lt
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_of_half_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.valMinAbs_natCast_of_half_lt"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_valminabs_natcast_of_half_lt
  unless ax.isEmpty do throwError "Axioms in ZMod.valMinAbs_natCast_of_half_lt: {ax}"
  logInfo "exact zero-axiom: ZMod.valMinAbs_natCast_of_half_lt"
  let s ← getConstInfo ``ZMod.natCast_natAbs_valMinAbs
  let t ← getConstInfo ``Peanlib.ZModInt.zmin_auto_zmod_natcast_natabs_valminabs
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ZMod.natCast_natAbs_valMinAbs"
  let ax ← collectAxioms ``Peanlib.ZModInt.zmin_auto_zmod_natcast_natabs_valminabs
  unless ax.isEmpty do throwError "Axioms in ZMod.natCast_natAbs_valMinAbs: {ax}"
  logInfo "exact zero-axiom: ZMod.natCast_natAbs_valMinAbs"
