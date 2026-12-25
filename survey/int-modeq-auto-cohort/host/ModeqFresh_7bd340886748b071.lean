import ModeqPort_7bd340886748b071

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.sub_modulus_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_sub_modulus_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.sub_modulus_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_sub_modulus_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.sub_modulus_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.sub_modulus_modEq_iff"
