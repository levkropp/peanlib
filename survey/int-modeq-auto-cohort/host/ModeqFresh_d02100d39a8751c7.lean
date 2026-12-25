import ModeqPort_d02100d39a8751c7

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.add_left
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.add_left"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_left
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.add_left: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.add_left"
