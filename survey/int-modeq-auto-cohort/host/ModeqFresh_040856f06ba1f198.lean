import ModeqPort_040856f06ba1f198

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_sub_modulus_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_modulus_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_sub_modulus_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_modulus_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_sub_modulus_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_sub_modulus_iff"
