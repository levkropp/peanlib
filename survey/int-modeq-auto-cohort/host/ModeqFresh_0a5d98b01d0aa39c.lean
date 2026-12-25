import ModeqPort_0a5d98b01d0aa39c

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_zero_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_zero_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_zero_iff
  unless ax.isEmpty do throwError "Axioms in Int.modEq_zero_iff: {ax}"
  logInfo "exact zero-axiom: Int.modEq_zero_iff"
