import ModeqPort_de20b5d64ca96707

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.neg
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.neg"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_neg
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.neg: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.neg"
