import ModeqPort_60166b49fef39b22

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_one
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_one"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_one
  unless ax.isEmpty do throwError "Axioms in Int.modEq_one: {ax}"
  logInfo "exact zero-axiom: Int.modEq_one"
