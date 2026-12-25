import ModeqPort_d27552f84a55156a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul_left'
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_left__prime
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul_left'"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul_left__prime
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul_left': {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul_left'"
