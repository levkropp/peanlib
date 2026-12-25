import ENatLayerSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_9adc2e349c03
import Lean.Util.CollectAxioms
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem enatl_auto_enat_withbot_add_le_add_natcast_right_iff : ∀ (a b:WithBot ENat) (c:Nat), ble (badd a (bcast c)) (badd b (bcast c))↔ble a b := by
  exact bAddLeCancelRightCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatl_auto_enat_withbot_add_le_add_one_right_iff : ∀ (a b:WithBot ENat), ble (badd a (bcast 1)) (badd b (bcast 1))↔ble a b := by
  intro a b
  exact bAddLeCancelRightCF Replay_enatc_subbound_9adc2e349c03.exportedNegative a b 1

theorem enatl_auto_enat_withbot_add_le_add_natcast_left_iff : ∀ (a b:WithBot ENat) (c:Nat), ble (badd (bcast c) a) (badd (bcast c) b)↔ble a b := by
  exact bAddLeCancelCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatl_auto_enat_withbot_add_le_add_one_left_iff : ∀ (a b:WithBot ENat), ble (badd (bcast 1) a) (badd (bcast 1) b)↔ble a b := by
  intro a b
  exact bAddLeCancelCF Replay_enatc_subbound_9adc2e349c03.exportedNegative a b 1
end Peanlib.ENatLayer

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.WithBot.add_le_add_natCast_right_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_natcast_right_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_le_add_natCast_right_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_natcast_right_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_le_add_natCast_right_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_le_add_natCast_right_iff"
  let s ← getConstInfo ``ENat.WithBot.add_le_add_one_right_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_one_right_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_le_add_one_right_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_one_right_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_le_add_one_right_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_le_add_one_right_iff"
  let s ← getConstInfo ``ENat.WithBot.add_le_add_natCast_left_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_natcast_left_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_le_add_natCast_left_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_natcast_left_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_le_add_natCast_left_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_le_add_natCast_left_iff"
  let s ← getConstInfo ``ENat.WithBot.add_le_add_one_left_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_one_left_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_le_add_one_left_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_le_add_one_left_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_le_add_one_left_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_le_add_one_left_iff"
