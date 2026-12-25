import ModeqPort_dd40d3c61998f8f7

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modulus_add_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modulus_add_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modulus_add_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modulus_add_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.modulus_add_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.modulus_add_modEq_iff"
