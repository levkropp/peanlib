import DivFinalPort_8b4dc38359e8f247

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.ediv_of_neg_of_pos
  let t ← getConstInfo ``Peanlib.SignedDiv.divfinal_auto_int_ediv_of_neg_of_pos
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.ediv_of_neg_of_pos"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divfinal_auto_int_ediv_of_neg_of_pos
  unless ax.isEmpty do throwError "Axioms in Int.ediv_of_neg_of_pos: {ax}"
  logInfo "exact zero-axiom: Int.ediv_of_neg_of_pos"
