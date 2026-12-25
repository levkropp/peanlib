import ModeqPort_296e36505d13716f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.sub
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.sub"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_sub
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.sub: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.sub"
