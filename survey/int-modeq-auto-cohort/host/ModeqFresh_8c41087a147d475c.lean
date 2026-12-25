import ModeqPort_8c41087a147d475c

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ModEq.refl
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_refl
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.refl"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_refl
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.refl: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.refl"
  let s ← getConstInfo ``Int.ModEq.rfl
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modeq_rfl
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ModEq.rfl"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modeq_rfl
  unless ax.isEmpty do throwError "Axioms in Int.ModEq.rfl: {ax}"
  logInfo "exact zero-axiom: Int.ModEq.rfl"
