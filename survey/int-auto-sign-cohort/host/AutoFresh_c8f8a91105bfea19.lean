import AutoPort_c8f8a91105bfea19

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.nonneg_or_nonpos_of_mul_nonneg
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_nonneg_or_nonpos_of_mul_nonneg
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_nonneg_or_nonpos_of_mul_nonneg
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.nonneg_or_nonpos_of_mul_nonneg"
