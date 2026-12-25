import DivPolyPort_9d5b88c4d7dc16f9

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.mod_modEq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_mod_modeq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.mod_modEq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_mod_modeq
  unless ax.isEmpty do throwError "Axioms in Int.mod_modEq: {ax}"
  logInfo "exact zero-axiom: Int.mod_modEq"
