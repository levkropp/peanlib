import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_225bda567cee
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_self_le_mul_right : ∀ (c a:ENat), c≠ezero→a≤emul a c := by
  intro c a hc
  exact eSelfMulCF Replay_enatc_selfmul_225bda567cee.exportedNegative a c hc

theorem enatc_auto_enat_self_le_mul_left : ∀ (c a:ENat), c≠ezero→a≤emul c a := by
  intro c a hc
  exact eSelfMulLeftCF Replay_enatc_selfmul_225bda567cee.exportedNegative a c hc
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.self_le_mul_right
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_self_le_mul_right
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.self_le_mul_right"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_self_le_mul_right
  unless ax.isEmpty do throwError "Axioms in ENat.self_le_mul_right: {ax}"
  logInfo "exact zero-axiom: ENat.self_le_mul_right"
  let s ← getConstInfo ``ENat.self_le_mul_left
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_self_le_mul_left
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.self_le_mul_left"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_self_le_mul_left
  unless ax.isEmpty do throwError "Axioms in ENat.self_le_mul_left: {ax}"
  logInfo "exact zero-axiom: ENat.self_le_mul_left"
