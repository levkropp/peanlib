import ModeqPort_da1d3155dc00796f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.neg_modEq_neg
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_neg_modeq_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.neg_modEq_neg"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_neg_modeq_neg
  unless ax.isEmpty do throwError "Axioms in Int.neg_modEq_neg: {ax}"
  logInfo "exact zero-axiom: Int.neg_modEq_neg"
