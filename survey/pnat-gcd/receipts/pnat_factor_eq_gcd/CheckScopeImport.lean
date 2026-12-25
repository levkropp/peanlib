import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.factor_eq_gcd_left, ``Peanlib.PNatGcdScope.factor_eq_gcd_left), (``PNat.Coprime.factor_eq_gcd_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_right), (``PNat.Coprime.factor_eq_gcd_left_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_left_right), (``PNat.Coprime.factor_eq_gcd_right_right, ``Peanlib.PNatGcdScope.factor_eq_gcd_right_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
