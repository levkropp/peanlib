import AutoPort_fc93ba7ff6252a44

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_nonneg_of_nonneg_or_nonpos
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_mul_nonneg_of_nonneg_or_nonpos
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_mul_nonneg_of_nonneg_or_nonpos
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.mul_nonneg_of_nonneg_or_nonpos"
