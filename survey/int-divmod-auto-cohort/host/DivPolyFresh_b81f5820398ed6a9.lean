import DivPolyPort_b81f5820398ed6a9

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_mul_right_mod
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_right_mod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mod_mul_right_mod"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_right_mod
  unless ax.isEmpty do throwError "Axioms in Int.mod_mul_right_mod: {ax}"
  logInfo "exact zero-axiom: Int.mod_mul_right_mod"
