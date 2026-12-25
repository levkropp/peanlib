import ModeqPort_67a5bdcf90d37f43

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_add_mul_modulus_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_mul_modulus_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_add_mul_modulus_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_mul_modulus_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_add_mul_modulus_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_add_mul_modulus_iff"
