import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_9adc2e349c03
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_addlecancellable_of_ne_top : ∀ (a:ENat), a≠etop→AddLECancellable a := by
  exact eCancelClassCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatc_auto_enat_addlecancellable_of_lt_top : ∀ (a:ENat), a<etop→AddLECancellable a := by
  exact eCancelClassLtCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatc_auto_enat_addlecancellable_natcast : ∀ (a:Nat), AddLECancellable (a:ENat) := by
  exact eCancelClassNatCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatc_auto_enat_le_sub_of_add_le_left : ∀ (a b c:ENat), a≠etop→a+b≤c→b≤c-a := by
  exact eSubBoundCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatc_auto_enat_le_sub_of_add_le_right : ∀ (a b c:ENat), b≠etop→a+b≤c→a≤c-b := by
  exact eSubBoundRightCF Replay_enatc_subbound_9adc2e349c03.exportedNegative

theorem enatc_auto_enat_le_sub_one_of_lt : ∀ (a b:ENat), a<b→a≤b-eone := by
  exact eLeSubOneCF Replay_enatc_subbound_9adc2e349c03.exportedNegative
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.addLECancellable_of_ne_top
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_of_ne_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.addLECancellable_of_ne_top"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_of_ne_top
  unless ax.isEmpty do throwError "Axioms in ENat.addLECancellable_of_ne_top: {ax}"
  logInfo "exact zero-axiom: ENat.addLECancellable_of_ne_top"
  let s ← getConstInfo ``ENat.addLECancellable_of_lt_top
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_of_lt_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.addLECancellable_of_lt_top"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_of_lt_top
  unless ax.isEmpty do throwError "Axioms in ENat.addLECancellable_of_lt_top: {ax}"
  logInfo "exact zero-axiom: ENat.addLECancellable_of_lt_top"
  let s ← getConstInfo ``ENat.addLECancellable_natCast
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_natcast
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.addLECancellable_natCast"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_addlecancellable_natcast
  unless ax.isEmpty do throwError "Axioms in ENat.addLECancellable_natCast: {ax}"
  logInfo "exact zero-axiom: ENat.addLECancellable_natCast"
  let s ← getConstInfo ``ENat.le_sub_of_add_le_left
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_of_add_le_left
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.le_sub_of_add_le_left"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_of_add_le_left
  unless ax.isEmpty do throwError "Axioms in ENat.le_sub_of_add_le_left: {ax}"
  logInfo "exact zero-axiom: ENat.le_sub_of_add_le_left"
  let s ← getConstInfo ``ENat.le_sub_of_add_le_right
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_of_add_le_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.le_sub_of_add_le_right"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_of_add_le_right
  unless ax.isEmpty do throwError "Axioms in ENat.le_sub_of_add_le_right: {ax}"
  logInfo "exact zero-axiom: ENat.le_sub_of_add_le_right"
  let s ← getConstInfo ``ENat.le_sub_one_of_lt
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_one_of_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.le_sub_one_of_lt"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_le_sub_one_of_lt
  unless ax.isEmpty do throwError "Axioms in ENat.le_sub_one_of_lt: {ax}"
  logInfo "exact zero-axiom: ENat.le_sub_one_of_lt"
