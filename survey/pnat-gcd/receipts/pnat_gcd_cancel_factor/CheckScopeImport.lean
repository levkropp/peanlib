import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.Coprime.gcd_mul_left_cancel, ``Peanlib.PNatGcdScope.gcd_mul_left_cancel), (``PNat.Coprime.gcd_mul_right_cancel, ``Peanlib.PNatGcdScope.gcd_mul_right_cancel), (``PNat.Coprime.gcd_mul_left_cancel_right, ``Peanlib.PNatGcdScope.gcd_mul_left_cancel_right), (``PNat.Coprime.gcd_mul_right_cancel_right, ``Peanlib.PNatGcdScope.gcd_mul_right_cancel_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
