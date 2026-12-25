import CancelPort_f62a01e7bc425221

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_right_cancel_iff'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_right_cancel_iff__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_right_cancel_iff'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_right_cancel_iff__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_right_cancel_iff': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_right_cancel_iff'"
