import ModeqPort_01171608a6d1228f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_neg
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_neg"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_neg
  unless ax.isEmpty do throwError "Axioms in Int.modEq_neg: {ax}"
  logInfo "exact zero-axiom: Int.modEq_neg"
