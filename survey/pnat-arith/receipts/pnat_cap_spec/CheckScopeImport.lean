import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.toPNat'_zero, ``Peanlib.PNatArithmeticScope.toPNat_zero), (``Nat.toPNat'_coe, ``Peanlib.PNatArithmeticScope.toPNat_coe_all), (``PNat.toPNat'_coe, ``Peanlib.PNatArithmeticScope.toPNat_coe_pos), (``PNat.coe_toPNat', ``Peanlib.PNatArithmeticScope.coe_toPNat), (``PNat.succPNat_natPred, ``Peanlib.PNatArithmeticScope.succPNat_natPred)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
