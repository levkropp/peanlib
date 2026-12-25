import DivPort_8c345f6f3a8abc88

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_div_iff_of_dvd_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_div_iff_of_dvd_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_le_div_iff_of_dvd_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.le_div_iff_of_dvd_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.le_div_iff_of_dvd_of_pos"
