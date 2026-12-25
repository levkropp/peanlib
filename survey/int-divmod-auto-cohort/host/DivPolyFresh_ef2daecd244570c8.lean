import DivPolyPort_ef2daecd244570c8

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.emod_eq_sub_self_emod
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_emod_eq_sub_self_emod
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.emod_eq_sub_self_emod"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_emod_eq_sub_self_emod
  unless ax.isEmpty do throwError "Axioms in Int.emod_eq_sub_self_emod: {ax}"
  logInfo "exact zero-axiom: Int.emod_eq_sub_self_emod"
