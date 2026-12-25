import ModeqPort_cf5130c66e05c95b

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.mul
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.mul"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_mul
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.mul: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.mul"
