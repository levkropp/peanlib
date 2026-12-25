import ModeqPort_ef4a632455ebb61a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.of_mul_left
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_mul_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.of_mul_left"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_mul_left
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.of_mul_left: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.of_mul_left"
