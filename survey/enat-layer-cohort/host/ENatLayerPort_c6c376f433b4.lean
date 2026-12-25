import ENatLayerSupport
import Mathlib.Data.Int.Lemmas
import ENatLayerReplay_c6c376f433b4
import Lean.Util.CollectAxioms
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem enatl_auto_enat_natcast_lift : ∀ (a:ENat) (h:a<etop), ((elift a h:Nat):ENat)=a := by
  exact eliftCastCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_lift_lt_iff : ∀ (a:ENat) (h:a<etop) (n:Nat), elift a h<n↔a<(n:ENat) := by
  exact eliftLtCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_lift_le_iff : ∀ (a:ENat) (h:a<etop) (n:Nat), elift a h≤n↔a≤(n:ENat) := by
  exact eliftLeCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_lt_lift_iff : ∀ (n:Nat) (a:ENat) (h:a<etop), n<elift a h↔(n:ENat)<a := by
  exact ltEliftCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_le_lift_iff : ∀ (n:Nat) (a:ENat) (h:a<etop), n≤elift a h↔(n:ENat)≤a := by
  exact leEliftCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_lift_zero : elift ezero (eNatLtTop 0)=0 := by
  exact eliftNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative 0

theorem enatl_auto_enat_lift_one : elift eone (eNatLtTop 1)=1 := by
  exact eliftNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative 1

theorem enatl_auto_enat_lift_ofnat : ∀ (n:Nat) [h:n.AtLeastTwo], elift (n:ENat) (eNatLtTop n)=n := by
  intro n h
  exact eliftNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative n

theorem enatl_auto_enat_lift_add : ∀ (a b:ENat) (h:a+b<etop), elift (a+b) h=elift a (eAddLtLeft a b h)+elift b (eAddLtRight a b h) := by
  exact eliftAddCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_lift_eq_tonat_of_lt_top : ∀ (a:ENat) (h:a<etop), elift a h=ENat.toNat a := by
  exact eliftToNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative

theorem enatl_auto_enat_tonat_eq_iff_eq_natcast : ∀ (a:ENat) (n:Nat) [h:@NeZero Nat ⟨0⟩ n], ENat.toNat a=n↔a=(n:ENat) := by
  intro a n h
  exact eToNatEqCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative a n (@NeZero.ne Nat ⟨0⟩ n h)

theorem enatl_auto_enat_tonat_ofnat : ∀ (n:Nat) [h:n.AtLeastTwo], ENat.toNat (n:ENat)=n := by
  intro n h
  exact (eliftToNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative _ (eNatLtTop n)).symm.trans (eliftNatCF Replay_enatl_liftcode_c6c376f433b4.exportedNegative n)
end Peanlib.ENatLayer

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.natCast_lift
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_natcast_lift
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.natCast_lift"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_natcast_lift
  unless ax.isEmpty do throwError "Axioms in ENat.natCast_lift: {ax}"
  logInfo "exact zero-axiom: ENat.natCast_lift"
  let s ← getConstInfo ``ENat.lift_lt_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_lt_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_lt_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_lt_iff
  unless ax.isEmpty do throwError "Axioms in ENat.lift_lt_iff: {ax}"
  logInfo "exact zero-axiom: ENat.lift_lt_iff"
  let s ← getConstInfo ``ENat.lift_le_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_le_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_le_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_le_iff
  unless ax.isEmpty do throwError "Axioms in ENat.lift_le_iff: {ax}"
  logInfo "exact zero-axiom: ENat.lift_le_iff"
  let s ← getConstInfo ``ENat.lt_lift_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lt_lift_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lt_lift_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lt_lift_iff
  unless ax.isEmpty do throwError "Axioms in ENat.lt_lift_iff: {ax}"
  logInfo "exact zero-axiom: ENat.lt_lift_iff"
  let s ← getConstInfo ``ENat.le_lift_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_le_lift_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.le_lift_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_le_lift_iff
  unless ax.isEmpty do throwError "Axioms in ENat.le_lift_iff: {ax}"
  logInfo "exact zero-axiom: ENat.le_lift_iff"
  let s ← getConstInfo ``ENat.lift_zero
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_zero
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_zero"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_zero
  unless ax.isEmpty do throwError "Axioms in ENat.lift_zero: {ax}"
  logInfo "exact zero-axiom: ENat.lift_zero"
  let s ← getConstInfo ``ENat.lift_one
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_one
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_one"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_one
  unless ax.isEmpty do throwError "Axioms in ENat.lift_one: {ax}"
  logInfo "exact zero-axiom: ENat.lift_one"
  let s ← getConstInfo ``ENat.lift_ofNat
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_ofnat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_ofNat"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_ofnat
  unless ax.isEmpty do throwError "Axioms in ENat.lift_ofNat: {ax}"
  logInfo "exact zero-axiom: ENat.lift_ofNat"
  let s ← getConstInfo ``ENat.lift_add
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_add"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_add
  unless ax.isEmpty do throwError "Axioms in ENat.lift_add: {ax}"
  logInfo "exact zero-axiom: ENat.lift_add"
  let s ← getConstInfo ``ENat.lift_eq_toNat_of_lt_top
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_lift_eq_tonat_of_lt_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lift_eq_toNat_of_lt_top"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_lift_eq_tonat_of_lt_top
  unless ax.isEmpty do throwError "Axioms in ENat.lift_eq_toNat_of_lt_top: {ax}"
  logInfo "exact zero-axiom: ENat.lift_eq_toNat_of_lt_top"
  let s ← getConstInfo ``ENat.toNat_eq_iff_eq_natCast
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_tonat_eq_iff_eq_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.toNat_eq_iff_eq_natCast"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_tonat_eq_iff_eq_natcast
  unless ax.isEmpty do throwError "Axioms in ENat.toNat_eq_iff_eq_natCast: {ax}"
  logInfo "exact zero-axiom: ENat.toNat_eq_iff_eq_natCast"
  let s ← getConstInfo ``ENat.toNat_ofNat
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_tonat_ofnat
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.toNat_ofNat"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_tonat_ofnat
  unless ax.isEmpty do throwError "Axioms in ENat.toNat_ofNat: {ax}"
  logInfo "exact zero-axiom: ENat.toNat_ofNat"
