import ModeqPort_5fe8966e128e95c0

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_modulus_add_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_mul_modulus_add_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mul_modulus_add_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_mul_modulus_add_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.mul_modulus_add_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.mul_modulus_add_modEq_iff"
