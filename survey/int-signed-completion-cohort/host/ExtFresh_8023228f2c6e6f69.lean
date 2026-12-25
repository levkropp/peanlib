import ExtPort_8023228f2c6e6f69

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ext_ediv_modEq_iff
  let t ← getConstInfo ``Peanlib.SignedDiv.divext_auto_int_ext_ediv_modeq_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ext_ediv_modEq_iff"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divext_auto_int_ext_ediv_modeq_iff
  unless ax.isEmpty do throwError "Axioms in Int.ext_ediv_modEq_iff: {ax}"
  logInfo "exact zero-axiom: Int.ext_ediv_modEq_iff"
