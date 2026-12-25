import ModeqPort_5ad66543378bdf67

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Dvd.dvd.modEq_zero_int
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_modeq_zero_int
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Dvd.dvd.modEq_zero_int"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_dvd_dvd_modeq_zero_int
  unless ax.isEmpty do throwError "Axioms in Dvd.dvd.modEq_zero_int: {ax}"
  logInfo "exact zero-axiom: Dvd.dvd.modEq_zero_int"
