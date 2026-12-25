import ModeqPort_49526be091dce065

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Dvd.dvd.zero_modEq_int
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_zero_modeq_int
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Dvd.dvd.zero_modEq_int"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_zero_modeq_int
  unless ax.isEmpty do throwError "Axioms in Dvd.dvd.zero_modEq_int: {ax}"
  logInfo "exact zero-axiom: Dvd.dvd.zero_modEq_int"
