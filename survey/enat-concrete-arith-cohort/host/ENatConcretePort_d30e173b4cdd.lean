import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_d30e173b4cdd
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_add_lt_add : ∀ (a b c d:ENat), a<c→b<d→a+b<c+d := by
  intro a b c d hac hbd
  exact eAddStrictBothCF Replay_enatc_addstrict_d30e173b4cdd.exportedNegative a c b d hac hbd

theorem enatc_auto_enat_add_lt_add_of_le_of_lt : ∀ (a b c d:ENat), a≠etop→a≤b→c<d→a+c<b+d := by
  exact eAddStrictMixedCF Replay_enatc_addstrict_d30e173b4cdd.exportedNegative

theorem enatc_auto_enat_add_lt_add_of_lt_of_le : ∀ (a b c d:ENat), c≠etop→a<b→c≤d→a+c<b+d := by
  exact eAddStrictOtherCF Replay_enatc_addstrict_d30e173b4cdd.exportedNegative

theorem enatc_auto_enat_lt_add_left : ∀ (n k:ENat), n≠etop→ezero<k→n<k+n := by
  exact eLtAddLeftCF Replay_enatc_addstrict_d30e173b4cdd.exportedNegative
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.add_lt_add
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_lt_add"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add
  unless ax.isEmpty do throwError "Axioms in ENat.add_lt_add: {ax}"
  logInfo "exact zero-axiom: ENat.add_lt_add"
  let s ← getConstInfo ``ENat.add_lt_add_of_le_of_lt
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add_of_le_of_lt
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_lt_add_of_le_of_lt"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add_of_le_of_lt
  unless ax.isEmpty do throwError "Axioms in ENat.add_lt_add_of_le_of_lt: {ax}"
  logInfo "exact zero-axiom: ENat.add_lt_add_of_le_of_lt"
  let s ← getConstInfo ``ENat.add_lt_add_of_lt_of_le
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add_of_lt_of_le
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.add_lt_add_of_lt_of_le"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_add_lt_add_of_lt_of_le
  unless ax.isEmpty do throwError "Axioms in ENat.add_lt_add_of_lt_of_le: {ax}"
  logInfo "exact zero-axiom: ENat.add_lt_add_of_lt_of_le"
  let s ← getConstInfo ``ENat.lt_add_left
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_lt_add_left
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.lt_add_left"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_lt_add_left
  unless ax.isEmpty do throwError "Axioms in ENat.lt_add_left: {ax}"
  logInfo "exact zero-axiom: ENat.lt_add_left"
