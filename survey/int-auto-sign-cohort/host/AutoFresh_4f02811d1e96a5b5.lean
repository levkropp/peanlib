import AutoPort_4f02811d1e96a5b5

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mul_nonpos_iff
  let t ← getConstInfo ``Peanlib.SignedEncoding.signed_auto_int_mul_nonpos_iff
  unless ← isDefEq s.type t.type do throwError "Exact imported source type mismatch"
  let ax ← collectAxioms ``Peanlib.SignedEncoding.signed_auto_int_mul_nonpos_iff
  unless ax.isEmpty do throwError "Axioms in exact port: {ax}"
  logInfo "exact zero-axiom: Int.mul_nonpos_iff"
