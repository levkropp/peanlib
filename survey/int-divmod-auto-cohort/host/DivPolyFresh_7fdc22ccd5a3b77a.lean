import DivPolyPort_7fdc22ccd5a3b77a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_mul_of_div_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_dvd_mul_of_div_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_mul_of_div_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_dvd_mul_of_div_dvd
  unless ax.isEmpty do throwError "Axioms in Int.dvd_mul_of_div_dvd: {ax}"
  logInfo "exact zero-axiom: Int.dvd_mul_of_div_dvd"
