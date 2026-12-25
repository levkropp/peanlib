import ModeqPort_f53777e198ada5fa

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.symm
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_symm
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.symm"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_symm
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.symm: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.symm"
