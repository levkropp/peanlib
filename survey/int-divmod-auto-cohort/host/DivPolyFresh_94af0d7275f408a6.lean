import DivPolyPort_94af0d7275f408a6

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.eq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_modeq_eq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.eq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_modeq_eq
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.eq: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.eq"
