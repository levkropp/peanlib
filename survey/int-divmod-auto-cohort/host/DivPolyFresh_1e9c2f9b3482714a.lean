import DivPolyPort_1e9c2f9b3482714a

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let s ← getConstInfo ``Int.div_dvd_iff_dvd_mul
  let t ← getConstInfo ``Peanlib.SignedDiv.divpoly_auto_int_div_dvd_iff_dvd_mul
  unless ← isDefEq s.type t.type do throwError "Type mismatch: Int.div_dvd_iff_dvd_mul"
  let ax ← collectAxioms ``Peanlib.SignedDiv.divpoly_auto_int_div_dvd_iff_dvd_mul
  unless ax.isEmpty do throwError "Axioms in Int.div_dvd_iff_dvd_mul: {ax}"
  logInfo "exact zero-axiom: Int.div_dvd_iff_dvd_mul"
