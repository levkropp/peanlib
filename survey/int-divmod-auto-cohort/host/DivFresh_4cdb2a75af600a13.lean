import DivPort_4cdb2a75af600a13

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_le_div_iff_of_dvd_of_pos_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_pos_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_le_div_iff_of_dvd_of_pos_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_div_le_div_iff_of_dvd_of_pos_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.div_le_div_iff_of_dvd_of_pos_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.div_le_div_iff_of_dvd_of_pos_of_pos"
