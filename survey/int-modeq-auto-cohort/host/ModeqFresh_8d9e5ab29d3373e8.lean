import ModeqPort_8d9e5ab29d3373e8

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_sub
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_sub"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ax.isEmpty do throwError "Axioms in Int.modEq_sub: {ax}"
  logInfo "exact zero-axiom: Int.modEq_sub"
