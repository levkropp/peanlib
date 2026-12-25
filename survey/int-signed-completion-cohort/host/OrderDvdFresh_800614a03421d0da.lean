import OrderDvdPort_800614a03421d0da

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_zero_of_dvd_of_nonneg_of_lt
  let t ← getConstInfo ``Peanlib.SignedDiv.order_dvd_int_eq_zero_of_dvd_of_nonneg_of_lt
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.eq_zero_of_dvd_of_nonneg_of_lt"
  let ax ← collectAxioms ``Peanlib.SignedDiv.order_dvd_int_eq_zero_of_dvd_of_nonneg_of_lt
  unless ax.isEmpty do throwError "Axioms in Int.eq_zero_of_dvd_of_nonneg_of_lt: {ax}"
  logInfo "exact zero-axiom: Int.eq_zero_of_dvd_of_nonneg_of_lt"
