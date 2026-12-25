import AutoPort_018a8eceb8389e4f

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_neg_iff
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_mul_neg_iff
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_mul_neg_iff
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.mul_neg_iff"
