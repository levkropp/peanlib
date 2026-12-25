import ModeqPort_aa5c78075bffe6dd

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.of_mul_right
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_mul_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.of_mul_right"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_mul_right
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.of_mul_right: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.of_mul_right"
