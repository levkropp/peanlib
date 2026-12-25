import DivPolyPort_9c77d99927fe73a3

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_mul_div_of_mul_eq_mul_of_dvd_left
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_eq_mul_div_of_mul_eq_mul_of_dvd_left
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_mul_div_of_mul_eq_mul_of_dvd_left"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_eq_mul_div_of_mul_eq_mul_of_dvd_left
  unless ax.isEmpty do throwError "Axioms in Int.eq_mul_div_of_mul_eq_mul_of_dvd_left: {ax}"
  logInfo "exact zero-axiom: Int.eq_mul_div_of_mul_eq_mul_of_dvd_left"
