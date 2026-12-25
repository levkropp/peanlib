import DivPort_59582b2f8f5765bb

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_le_div_iff_of_dvd_of_neg_of_neg
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_neg_of_neg
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_le_div_iff_of_dvd_of_neg_of_neg"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_neg_of_neg
  unless ax.isEmpty do throwError "Axioms in Int.div_le_div_iff_of_dvd_of_neg_of_neg: {ax}"
  logInfo "exact zero-axiom: Int.div_le_div_iff_of_dvd_of_neg_of_neg"
