import DivPolyPort_6f86177335d032eb

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_mul_left_mod
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_left_mod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mod_mul_left_mod"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mod_mul_left_mod
  unless ax.isEmpty do throwError "Axioms in Int.mod_mul_left_mod: {ax}"
  logInfo "exact zero-axiom: Int.mod_mul_left_mod"
