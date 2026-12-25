import ENatLayerSupport
import Mathlib.Data.Int.Lemmas
import ENatLayerReplay_fd06771f2459
import Lean.Util.CollectAxioms
namespace Peanlib.ENatLayer
open Peanlib.ENatBridge Peanlib.ENatPowerBridge Peanlib.ENatConcrete
theorem enatl_auto_enat_withbot_lt_add_one_iff : ∀ (n:WithBot ENat) (m:Nat), blt n (badd (bcast m) (bcast 1))↔ble n (bcast m) := by
  exact bLtAddOneIffCF Replay_enatl_succshift_fd06771f2459.exportedNegative

theorem enatl_auto_enat_withbot_add_one_le_iff : ∀ (n:Nat) (m:WithBot ENat), ble (badd (bcast n) (bcast 1)) m↔blt (bcast n) m := by
  exact bAddOneLeIffCF Replay_enatl_succshift_fd06771f2459.exportedNegative

theorem enatl_auto_enat_withbot_add_one_le_natcast_iff : ∀ (n:WithBot ENat) (m:Nat), ble (badd n (bcast 1)) (bcast m)↔blt n (bcast m) := by
  exact bAddOneLeNatIffCF Replay_enatl_succshift_fd06771f2459.exportedNegative

theorem enatl_auto_enat_withbot_add_one_le_zero_iff : ∀ (n:WithBot ENat), ble (badd n (bcast 1)) (bcast 0)↔n=bbot := by
  exact bAddOneLeZeroIffCF Replay_enatl_succshift_fd06771f2459.exportedNegative

theorem enatl_auto_enat_add_one_natcast_le_withtop_of_lt : ∀ (m:Nat) (n:WithTop ENat), tlt (tcast m) n→tle (tcast m.succ) n := by
  exact tAddOneNatCF Replay_enatl_succshift_fd06771f2459.exportedNegative

theorem enatl_auto_enat_one_le_iff_ne_zero_withtop : ∀ (n:WithTop ENat), tle (tcast 1) n↔n≠tcast 0 := by
  exact tOneLeNonzeroCF Replay_enatl_succshift_fd06771f2459.exportedNegative
end Peanlib.ENatLayer

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.WithBot.lt_add_one_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_lt_add_one_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.lt_add_one_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_lt_add_one_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.lt_add_one_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.lt_add_one_iff"
  let s ← getConstInfo ``ENat.WithBot.add_one_le_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_one_le_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_one_le_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_one_le_iff"
  let s ← getConstInfo ``ENat.WithBot.add_one_le_natCast_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_natcast_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_one_le_natCast_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_natcast_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_one_le_natCast_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_one_le_natCast_iff"
  let s ← getConstInfo ``ENat.WithBot.add_one_le_zero_iff
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_zero_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.WithBot.add_one_le_zero_iff"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_withbot_add_one_le_zero_iff
  unless ax.isEmpty do throwError "Axioms in ENat.WithBot.add_one_le_zero_iff: {ax}"
  logInfo "exact zero-axiom: ENat.WithBot.add_one_le_zero_iff"
  let s ← getConstInfo ``ENat.add_one_natCast_le_withTop_of_lt
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_add_one_natcast_le_withtop_of_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_one_natCast_le_withTop_of_lt"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_add_one_natcast_le_withtop_of_lt
  unless ax.isEmpty do throwError "Axioms in ENat.add_one_natCast_le_withTop_of_lt: {ax}"
  logInfo "exact zero-axiom: ENat.add_one_natCast_le_withTop_of_lt"
  let s ← getConstInfo ``ENat.one_le_iff_ne_zero_withTop
  let t ← getConstInfo ``Peanlib.ENatLayer.enatl_auto_enat_one_le_iff_ne_zero_withtop
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.one_le_iff_ne_zero_withTop"
  let ax ← collectAxioms ``Peanlib.ENatLayer.enatl_auto_enat_one_le_iff_ne_zero_withtop
  unless ax.isEmpty do throwError "Axioms in ENat.one_le_iff_ne_zero_withTop: {ax}"
  logInfo "exact zero-axiom: ENat.one_le_iff_ne_zero_withTop"
