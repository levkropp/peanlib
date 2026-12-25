import ModeqPort_2a81b46c0bdff286

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.add_modEq_left_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_add_modeq_left_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.add_modEq_left_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_add_modeq_left_iff
  unless ax.isEmpty do throwError "Axioms in Int.add_modEq_left_iff: {ax}"
  logInfo "exact zero-axiom: Int.add_modEq_left_iff"
