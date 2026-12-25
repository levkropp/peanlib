import ENatLayerSupport
import Mathlib.Data.Int.Lemmas
import ENatLayerReplay_c8bb78801581
import Lean.Util.CollectAxioms
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem enatl_auto_enat_succ_natcast : ∀ (n:Nat), esucc (n:ENat)=(n.succ:ENat) := by
  exact esuccNatCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_succ_top : esucc etop=etop := by
  exact esuccTopCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_succ_def : ∀ (a:ENat), esucc a=a+eone := by
  exact esuccAddCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_withbot_eq_top_iff_forall_ge : ∀ (a:WithBot ENat), a=btop↔∀ n:Nat,ble (bcast n) a := by
  exact bEqTopForallCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_add_one_eq_coe_top_iff : ∀ (n:WithTop ENat), tadd n (tcast 1)=tinner↔n=tinner := by
  exact tAddOneEqInnerCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_natcast_ne_coe_top : ∀ (n:Nat), tcast n≠tinner := by
  exact tNatNeInnerCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_natcast_le_of_coe_top_le_withtop : ∀ (N:WithTop ENat), tle tinner N→∀ (n:Nat), tle (tcast n) N := by
  exact tNatLeOfInnerCF Replay_enatl_succpos_c8bb78801581.exportedNegative

theorem enatl_auto_enat_natcast_lt_of_coe_top_le_withtop : ∀ (N:WithTop ENat), tle tinner N→∀ (n:Nat), tlt (tcast n) N := by
  exact tNatLtOfInnerCF Replay_enatl_succpos_c8bb78801581.exportedNegative
end Peanlib.ENatLayer

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.succ_natCast
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_succ_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.succ_natCast"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_succ_natcast
  unless ax.isEmpty do throwError "Axioms in ENat.succ_natCast: {ax}"
  logInfo "exact zero-axiom: ENat.succ_natCast"
  let s ← getConstInfo ``ENat.succ_top
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_succ_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.succ_top"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_succ_top
  unless ax.isEmpty do throwError "Axioms in ENat.succ_top: {ax}"
  logInfo "exact zero-axiom: ENat.succ_top"
  let s ← getConstInfo ``ENat.succ_def
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_succ_def
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.succ_def"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_succ_def
  unless ax.isEmpty do throwError "Axioms in ENat.succ_def: {ax}"
  logInfo "exact zero-axiom: ENat.succ_def"
  let s ← getConstInfo ``ENat.WithBot.eq_top_iff_forall_ge
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_eq_top_iff_forall_ge
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.eq_top_iff_forall_ge"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_eq_top_iff_forall_ge
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.eq_top_iff_forall_ge: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.eq_top_iff_forall_ge"
  let s ← getConstInfo ``ENat.add_one_eq_coe_top_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_add_one_eq_coe_top_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_one_eq_coe_top_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_add_one_eq_coe_top_iff
  unless ax.isEmpty do throwError "Axioms in ENat.add_one_eq_coe_top_iff: {ax}"
  logInfo "exact zero-axiom: ENat.add_one_eq_coe_top_iff"
  let s ← getConstInfo ``ENat.natCast_ne_coe_top
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_natcast_ne_coe_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.natCast_ne_coe_top"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_natcast_ne_coe_top
  unless ax.isEmpty do throwError "Axioms in ENat.natCast_ne_coe_top: {ax}"
  logInfo "exact zero-axiom: ENat.natCast_ne_coe_top"
  let s ← getConstInfo ``ENat.natCast_le_of_coe_top_le_withTop
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_natcast_le_of_coe_top_le_withtop
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.natCast_le_of_coe_top_le_withTop"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_natcast_le_of_coe_top_le_withtop
  unless ax.isEmpty do throwError "Axioms in ENat.natCast_le_of_coe_top_le_withTop: {ax}"
  logInfo "exact zero-axiom: ENat.natCast_le_of_coe_top_le_withTop"
  let s ← getConstInfo ``ENat.natCast_lt_of_coe_top_le_withTop
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_natcast_lt_of_coe_top_le_withtop
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.natCast_lt_of_coe_top_le_withTop"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_natcast_lt_of_coe_top_le_withtop
  unless ax.isEmpty do throwError "Axioms in ENat.natCast_lt_of_coe_top_le_withTop: {ax}"
  logInfo "exact zero-axiom: ENat.natCast_lt_of_coe_top_le_withTop"
