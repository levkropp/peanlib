import AutoPort_046c9e911d00352e

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.eq_one_or_neg_one_of_mul_eq_one'
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_eq_one_or_neg_one_of_mul_eq_one__prime
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_eq_one_or_neg_one_of_mul_eq_one__prime
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.eq_one_or_neg_one_of_mul_eq_one'"
