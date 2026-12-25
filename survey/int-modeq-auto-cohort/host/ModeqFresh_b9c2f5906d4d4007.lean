import ModeqPort_b9c2f5906d4d4007

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.add_left_cancel
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_left_cancel
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.add_left_cancel"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_left_cancel
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.add_left_cancel: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.add_left_cancel"
