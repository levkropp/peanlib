import ModeqPort_23146770f24c0539

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_right
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_right
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_right"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_right
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_right: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_right"
