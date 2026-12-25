import ModeqPort_0c884883ada34103

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_iff_dvd
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_iff_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_iff_dvd"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_iff_dvd
  unless ax.isEmpty do throwError "Axioms in Int.modEq_iff_dvd: {ax}"
  logInfo "exact zero-axiom: Int.modEq_iff_dvd"
