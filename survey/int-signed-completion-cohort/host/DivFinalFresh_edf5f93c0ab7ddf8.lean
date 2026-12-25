import DivFinalPort_edf5f93c0ab7ddf8

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.dvd_div_of_mul_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.divfinal_auto_int_dvd_div_of_mul_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.dvd_div_of_mul_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divfinal_auto_int_dvd_div_of_mul_dvd
  unless ax.isEmpty do throwError "Axioms in Int.dvd_div_of_mul_dvd: {ax}"
  logInfo "exact zero-axiom: Int.dvd_div_of_mul_dvd"
