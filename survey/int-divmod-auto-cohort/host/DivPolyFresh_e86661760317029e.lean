import DivPolyPort_e86661760317029e

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_iff_eq_of_div_eq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_modeq_iff_eq_of_div_eq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_iff_eq_of_div_eq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_modeq_iff_eq_of_div_eq
  unless ax.isEmpty do throwError "Axioms in Int.modEq_iff_eq_of_div_eq: {ax}"
  logInfo "exact zero-axiom: Int.modEq_iff_eq_of_div_eq"
