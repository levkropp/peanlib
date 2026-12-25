import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_58858b870b07
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_mul_le_mul_left_iff : ∀ (a x y:ENat), a≠ezero→a≠etop→(emul a x≤emul a y↔x≤y) := by
  exact eMulLeCF Replay_enatc_mulle_58858b870b07.exportedNegative

theorem enatc_auto_enat_mul_le_mul_right_iff : ∀ (a x y:ENat), a≠ezero→a≠etop→(emul x a≤emul y a↔x≤y) := by
  exact eMulLeRightCF Replay_enatc_mulle_58858b870b07.exportedNegative

theorem enatc_auto_enat_mul_le_mul_of_le_right : ∀ (a x y:ENat), x≤y→a≠ezero→a≠etop→emul x a≤emul y a := by
  exact eMulLeMonoRightCF Replay_enatc_mulle_58858b870b07.exportedNegative
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.mul_le_mul_left_iff
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_left_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_le_mul_left_iff"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_left_iff
  unless ax.isEmpty do throwError "Axioms in ENat.mul_le_mul_left_iff: {ax}"
  logInfo "exact zero-axiom: ENat.mul_le_mul_left_iff"
  let s ← getConstInfo ``ENat.mul_le_mul_right_iff
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_right_iff
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_le_mul_right_iff"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_right_iff
  unless ax.isEmpty do throwError "Axioms in ENat.mul_le_mul_right_iff: {ax}"
  logInfo "exact zero-axiom: ENat.mul_le_mul_right_iff"
  let s ← getConstInfo ``ENat.mul_le_mul_of_le_right
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_of_le_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_le_mul_of_le_right"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_mul_le_mul_of_le_right
  unless ax.isEmpty do throwError "Axioms in ENat.mul_le_mul_of_le_right: {ax}"
  logInfo "exact zero-axiom: ENat.mul_le_mul_of_le_right"
