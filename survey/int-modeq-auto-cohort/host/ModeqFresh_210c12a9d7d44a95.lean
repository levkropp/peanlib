import ModeqPort_210c12a9d7d44a95

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.add_right
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.add_right"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_right
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.add_right: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.add_right"
