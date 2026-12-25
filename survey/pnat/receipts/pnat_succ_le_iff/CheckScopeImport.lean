import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.succPNat_le_succPNat, ``Peanlib.PNatScope.nat_succPNat_le_succPNat), (``Nat.succPNat_mono, ``Peanlib.PNatScope.nat_succPNat_mono), (``PNat.natPred_le_natPred, ``Peanlib.PNatScope.pnat_natPred_le_natPred), (``PNat.natPred_monotone, ``Peanlib.PNatScope.pnat_natPred_monotone)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
