import DivPort_858a487ddc10568a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.lt_div_iff_of_dvd_of_neg
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_lt_div_iff_of_dvd_of_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.lt_div_iff_of_dvd_of_neg"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_lt_div_iff_of_dvd_of_neg
  unless ax.isEmpty do throwError "Axioms in Int.lt_div_iff_of_dvd_of_neg: {ax}"
  logInfo "exact zero-axiom: Int.lt_div_iff_of_dvd_of_neg"
