import ParityPort_2cb428c759281d5d

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.one_emod_two
  let t ← getConstInfo ``Peanlib.SignedDiv.parity_auto_int_one_emod_two
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.one_emod_two"
  let ax ← collectAxioms ``Peanlib.SignedDiv.parity_auto_int_one_emod_two
  unless ax.isEmpty do throwError "Axioms in Int.one_emod_two: {ax}"
  logInfo "exact zero-axiom: Int.one_emod_two"
