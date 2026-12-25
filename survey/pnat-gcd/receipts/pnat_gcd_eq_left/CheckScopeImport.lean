import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.gcd_eq_left_iff_dvd, ``Peanlib.PNatGcdScope.gcd_eq_left_iff_dvd), (``PNat.gcd_eq_right_iff_dvd, ``Peanlib.PNatGcdScope.gcd_eq_right_iff_dvd)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
