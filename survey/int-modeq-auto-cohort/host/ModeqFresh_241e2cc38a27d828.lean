import ModeqPort_241e2cc38a27d828

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_add_fac_self
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_fac_self
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_add_fac_self"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_add_fac_self
  unless ax.isEmpty do throwError "Axioms in Int.modEq_add_fac_self: {ax}"
  logInfo "exact zero-axiom: Int.modEq_add_fac_self"
