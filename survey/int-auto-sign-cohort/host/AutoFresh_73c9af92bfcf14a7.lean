import AutoPort_73c9af92bfcf14a7

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_eq_one_iff_eq_one_or_neg_one
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_mul_eq_one_iff_eq_one_or_neg_one
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_mul_eq_one_iff_eq_one_or_neg_one
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.mul_eq_one_iff_eq_one_or_neg_one"
