import ModeqPort_36dd8d4840f25a42

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.add_right_cancel'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_right_cancel__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.add_right_cancel'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_right_cancel__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.add_right_cancel': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.add_right_cancel'"
