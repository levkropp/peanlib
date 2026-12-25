import ParityPort_1d921390e94fc229

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.two_not_dvd_two_mul_add_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_two_not_dvd_two_mul_add_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.two_not_dvd_two_mul_add_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_two_not_dvd_two_mul_add_one
  unless ax.isEmpty do throwError "Axioms in Int.two_not_dvd_two_mul_add_one: {ax}"
  logInfo "exact zero-axiom: Int.two_not_dvd_two_mul_add_one"
