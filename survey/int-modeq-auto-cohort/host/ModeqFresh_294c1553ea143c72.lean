import ModeqPort_294c1553ea143c72

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_modulus_mul_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_modulus_mul_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_modulus_mul_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_modulus_mul_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_modulus_mul_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_modulus_mul_add_iff"
