import AutoPort_d54e8bbbe372e8c2

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_of_mul_eq_one
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_eq_of_mul_eq_one
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_eq_of_mul_eq_one
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.eq_of_mul_eq_one"
