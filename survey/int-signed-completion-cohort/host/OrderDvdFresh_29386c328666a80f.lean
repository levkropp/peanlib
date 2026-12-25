import OrderDvdPort_29386c328666a80f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.le_add_iff_lt_of_dvd_sub
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_le_add_iff_lt_of_dvd_sub
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.le_add_iff_lt_of_dvd_sub"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_le_add_iff_lt_of_dvd_sub
  unless ax.isEmpty do throwError "Axioms in Int.le_add_iff_lt_of_dvd_sub: {ax}"
  logInfo "exact zero-axiom: Int.le_add_iff_lt_of_dvd_sub"
