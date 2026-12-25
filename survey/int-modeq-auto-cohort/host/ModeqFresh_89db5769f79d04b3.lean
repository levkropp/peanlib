import ModeqPort_89db5769f79d04b3

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.add
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.add"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.add: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.add"
