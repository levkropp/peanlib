import ModeqPort_c1003a52125ee9dc

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.add_modulus_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_add_modulus_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.add_modulus_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_add_modulus_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.add_modulus_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.add_modulus_modEq_iff"
