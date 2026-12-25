import ModeqPort_57c190525a7d04ed

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.right_modEq_add_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_right_modeq_add_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.right_modEq_add_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_right_modeq_add_iff
  unless ax.isEmpty do throwError "Axioms in Int.right_modEq_add_iff: {ax}"
  logInfo "exact zero-axiom: Int.right_modEq_add_iff"
