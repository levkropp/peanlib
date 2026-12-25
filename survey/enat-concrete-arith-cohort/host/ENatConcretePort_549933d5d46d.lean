import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_549933d5d46d
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_add_left_injective_of_ne_top : ∀ (n:ENat), n≠etop→∀ (a b:ENat), a+n=b+n→a=b := by
  intro n h a b e
  exact eAddInjectRightCF Replay_enatc_addcancel_549933d5d46d.exportedNegative n a b h e

theorem enatc_auto_enat_add_right_injective_of_ne_top : ∀ (n:ENat), n≠etop→∀ (a b:ENat), n+a=n+b→a=b := by
  intro n h a b e
  exact eAddInjectCF Replay_enatc_addcancel_549933d5d46d.exportedNegative n a b h e
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.add_left_injective_of_ne_top
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_add_left_injective_of_ne_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_left_injective_of_ne_top"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_add_left_injective_of_ne_top
  unless ax.isEmpty do throwError "Axioms in ENat.add_left_injective_of_ne_top: {ax}"
  logInfo "exact zero-axiom: ENat.add_left_injective_of_ne_top"
  let s ← getConstInfo ``ENat.add_right_injective_of_ne_top
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_add_right_injective_of_ne_top
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_right_injective_of_ne_top"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_add_right_injective_of_ne_top
  unless ax.isEmpty do throwError "Axioms in ENat.add_right_injective_of_ne_top: {ax}"
  logInfo "exact zero-axiom: ENat.add_right_injective_of_ne_top"
