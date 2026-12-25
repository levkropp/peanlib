import ModeqPort_36665d78e28c5722

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.modulus_modEq_zero
  let t ← getConstInfo ``Peanlib.SignedCongr.modeq_auto_int_modulus_modeq_zero
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.modulus_modEq_zero"
  let ax ← collectAxioms ``Peanlib.SignedCongr.modeq_auto_int_modulus_modeq_zero
  unless ax.isEmpty do throwError "Axioms in Int.modulus_modEq_zero: {ax}"
  logInfo "exact zero-axiom: Int.modulus_modEq_zero"
