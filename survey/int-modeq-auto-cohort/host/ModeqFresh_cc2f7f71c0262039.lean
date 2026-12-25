import ModeqPort_cc2f7f71c0262039

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_mul_modulus_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_modulus_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_mul_modulus_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_modulus_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_mul_modulus_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_mul_modulus_add_iff"
