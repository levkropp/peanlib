import DivPolyPort_afc82bb3cc1c34d9

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.of_div
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_modeq_of_div
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.of_div"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_modeq_of_div
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.of_div: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.of_div"
