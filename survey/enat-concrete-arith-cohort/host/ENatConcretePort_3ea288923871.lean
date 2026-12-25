import ENatConcreteSupport
import Mathlib.Data.Int.Lemmas
import ENatConcreteReplay_3ea288923871
import Lean.Util.CollectAxioms
namespace Peanlib.ENatConcrete
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem enatc_auto_enat_mul_right_strictmono : ∀ (a:ENat), a≠ezero→a≠etop→∀ (x y:ENat), x<y→emul a x<emul a y := by
  intro a h0 ht x y h
  exact eMulStrictCF Replay_enatc_mulstrict_3ea288923871.exportedNegative a x y h0 ht h

theorem enatc_auto_enat_mul_left_strictmono : ∀ (a:ENat), a≠ezero→a≠etop→∀ (x y:ENat), x<y→emul x a<emul y a := by
  intro a h0 ht x y h
  exact eMulStrictRightCF Replay_enatc_mulstrict_3ea288923871.exportedNegative a x y h0 ht h
end Peanlib.ENatConcrete

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``ENat.mul_right_strictMono
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_mul_right_strictmono
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_right_strictMono"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_mul_right_strictmono
  unless ax.isEmpty do throwError "Axioms in ENat.mul_right_strictMono: {ax}"
  logInfo "exact zero-axiom: ENat.mul_right_strictMono"
  let s ← getConstInfo ``ENat.mul_left_strictMono
  let t ← getConstInfo ``Peanlib.ENatConcrete.enatc_auto_enat_mul_left_strictmono
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: ENat.mul_left_strictMono"
  let ax ← collectAxioms ``Peanlib.ENatConcrete.enatc_auto_enat_mul_left_strictmono
  unless ax.isEmpty do throwError "Axioms in ENat.mul_left_strictMono: {ax}"
  logInfo "exact zero-axiom: ENat.mul_left_strictMono"
