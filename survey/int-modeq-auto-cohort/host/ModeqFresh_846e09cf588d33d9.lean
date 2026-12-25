import ModeqPort_846e09cf588d33d9

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.sub_left
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.sub_left"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_left
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.sub_left: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.sub_left"
