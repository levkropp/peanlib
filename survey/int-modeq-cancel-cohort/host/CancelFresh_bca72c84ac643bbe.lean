import CancelPort_bca72c84ac643bbe

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_right_cancel'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_right_cancel__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_right_cancel'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_cancel_int_modeq_mul_right_cancel__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_right_cancel': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_right_cancel'"
