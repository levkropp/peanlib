import DivPort_ec8f0c585f4628cf

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.lt_div_iff_of_dvd_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divorder_auto_int_lt_div_iff_of_dvd_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.lt_div_iff_of_dvd_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divorder_auto_int_lt_div_iff_of_dvd_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.lt_div_iff_of_dvd_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.lt_div_iff_of_dvd_of_pos"
