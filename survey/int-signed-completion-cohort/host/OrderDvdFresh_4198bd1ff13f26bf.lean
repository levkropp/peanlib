import OrderDvdPort_4198bd1ff13f26bf

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_iff_pos_of_dvd
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_le_iff_pos_of_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_iff_pos_of_dvd"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_le_iff_pos_of_dvd
  unless ax.isEmpty do throwError "Axioms in Int.le_iff_pos_of_dvd: {ax}"
  logInfo "exact zero-axiom: Int.le_iff_pos_of_dvd"
