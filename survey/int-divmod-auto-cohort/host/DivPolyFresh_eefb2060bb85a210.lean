import DivPolyPort_eefb2060bb85a210

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ext_ediv_modEq
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_ext_ediv_modeq
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ext_ediv_modEq"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_ext_ediv_modeq
  unless ax.isEmpty do throwError "Axioms in Int.ext_ediv_modEq: {ax}"
  logInfo "exact zero-axiom: Int.ext_ediv_modEq"
