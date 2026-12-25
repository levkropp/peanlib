import DivPort_50e5b7b9a5aa7c85

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_lt_div_iff_of_dvd_of_neg_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_div_lt_div_iff_of_dvd_of_neg_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_lt_div_iff_of_dvd_of_neg_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_div_lt_div_iff_of_dvd_of_neg_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.div_lt_div_iff_of_dvd_of_neg_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.div_lt_div_iff_of_dvd_of_neg_of_pos"
