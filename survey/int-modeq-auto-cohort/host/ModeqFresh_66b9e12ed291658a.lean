import ModeqPort_66b9e12ed291658a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.trans
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_trans
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.trans"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_trans
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.trans: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.trans"
