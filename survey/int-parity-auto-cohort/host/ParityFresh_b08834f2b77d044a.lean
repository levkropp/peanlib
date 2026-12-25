import ParityPort_b08834f2b77d044a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_two_eq_zero_or_one
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_emod_two_eq_zero_or_one
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_two_eq_zero_or_one"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_emod_two_eq_zero_or_one
  unless ax.isEmpty do throwError "Axioms in Int.emod_two_eq_zero_or_one: {ax}"
  logInfo "exact zero-axiom: Int.emod_two_eq_zero_or_one"
