import ModeqPort_9edf536fae57cdce

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_sub_modulus_mul_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_modulus_mul_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_sub_modulus_mul_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_modulus_mul_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_sub_modulus_mul_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_sub_modulus_mul_iff"
