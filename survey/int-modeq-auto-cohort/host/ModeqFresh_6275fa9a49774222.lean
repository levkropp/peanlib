import ModeqPort_6275fa9a49774222

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.dvd_iff
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_dvd_iff
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.dvd_iff"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_dvd_iff
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.dvd_iff: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.dvd_iff"
