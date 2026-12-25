import ModeqPort_5d84a1f3936e0ac4

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.sub_right
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.sub_right"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub_right
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.sub_right: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.sub_right"
