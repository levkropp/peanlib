import ParityPort_b8af3e86c00a9ca6

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_dvd_mul_add_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_two_dvd_mul_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.two_dvd_mul_add_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_two_dvd_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.two_dvd_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.two_dvd_mul_add_one"
