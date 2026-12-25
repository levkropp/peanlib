import ModeqPort_8e329cff7e531826

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.left_modEq_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_left_modeq_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.left_modEq_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_left_modeq_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.left_modEq_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.left_modEq_add_iff"
