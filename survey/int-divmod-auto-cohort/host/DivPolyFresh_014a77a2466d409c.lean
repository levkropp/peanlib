import DivPolyPort_014a77a2466d409c

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_dvd_of_dvd_div
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mul_dvd_of_dvd_div
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mul_dvd_of_dvd_div"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mul_dvd_of_dvd_div
  unless ax.isEmpty do throwError "Axioms in Int.mul_dvd_of_dvd_div: {ax}"
  logInfo "exact zero-axiom: Int.mul_dvd_of_dvd_div"
