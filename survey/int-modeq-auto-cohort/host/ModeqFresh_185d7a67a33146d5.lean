import ModeqPort_185d7a67a33146d5

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modEq_comm
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_comm
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modEq_comm"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_comm
  unless ax.isEmpty do throwError "Axioms in Int.modEq_comm: {ax}"
  logInfo "exact zero-axiom: Int.modEq_comm"
