import ENatLayerSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_549933d5d46d
import Lean.Util.CollectAxioms
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem enatl_auto_enat_withbot_add_natcast_cancel : ∀ (a b:WithBot ENat) (c:Nat), badd a (bcast c)=badd b (bcast c)↔a=b := by
  exact bAddCancelCF Replay_enatc_addcancel_549933d5d46d.exportedNegative

theorem enatl_auto_enat_withbot_add_one_cancel : ∀ (a b:WithBot ENat), badd a (bcast 1)=badd b (bcast 1)↔a=b := by
  intro a b
  exact bAddCancelCF Replay_enatc_addcancel_549933d5d46d.exportedNegative a b 1

theorem enatl_auto_enat_withbot_add_ofnat_cancel : ∀ (a b:WithBot ENat) (c:Nat) [h:c.AtLeastTwo], badd a (bcast c)=badd b (bcast c)↔a=b := by
  intro a b c h
  exact bAddCancelCF Replay_enatc_addcancel_549933d5d46d.exportedNegative a b c

theorem enatl_auto_enat_withbot_natcast_add_cancel : ∀ (a b:WithBot ENat) (c:Nat), badd (bcast c) a=badd (bcast c) b↔a=b := by
  exact bAddCancelLeftCF Replay_enatc_addcancel_549933d5d46d.exportedNegative

theorem enatl_auto_enat_withbot_one_add_cancel : ∀ (a b:WithBot ENat), badd (bcast 1) a=badd (bcast 1) b↔a=b := by
  intro a b
  exact bAddCancelLeftCF Replay_enatc_addcancel_549933d5d46d.exportedNegative a b 1

theorem enatl_auto_enat_withbot_ofnat_add_cancel : ∀ (a b:WithBot ENat) (c:Nat) [h:c.AtLeastTwo], badd (bcast c) a=badd (bcast c) b↔a=b := by
  intro a b c h
  exact bAddCancelLeftCF Replay_enatc_addcancel_549933d5d46d.exportedNegative a b c
end Peanlib.ENatLayer

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.WithBot.add_natCast_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_natcast_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_natCast_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_natcast_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_natCast_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_natCast_cancel"
  let s ← getConstInfo ``ENat.WithBot.add_one_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_one_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_one_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_one_cancel"
  let s ← getConstInfo ``ENat.WithBot.add_ofNat_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_ofnat_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_ofNat_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_ofnat_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_ofNat_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_ofNat_cancel"
  let s ← getConstInfo ``ENat.WithBot.natCast_add_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_natcast_add_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.natCast_add_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_natcast_add_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.natCast_add_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.natCast_add_cancel"
  let s ← getConstInfo ``ENat.WithBot.one_add_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_one_add_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.one_add_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_one_add_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.one_add_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.one_add_cancel"
  let s ← getConstInfo ``ENat.WithBot.ofNat_add_cancel
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_ofnat_add_cancel
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.ofNat_add_cancel"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_ofnat_add_cancel
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.ofNat_add_cancel: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.ofNat_add_cancel"
