import ModeqPort_87068eb59b1651bb

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.of_dvd
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_dvd
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.of_dvd"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_of_dvd
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.of_dvd: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.of_dvd"
