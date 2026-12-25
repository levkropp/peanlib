import DivPort_56a758454ee11c3f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_div_iff_of_dvd_of_neg
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_div_iff_of_dvd_of_neg"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_neg
  unless ax.isEmpty do throwError "Axioms in Int.le_div_iff_of_dvd_of_neg: {ax}"
  logInfo "exact zero-axiom: Int.le_div_iff_of_dvd_of_neg"
