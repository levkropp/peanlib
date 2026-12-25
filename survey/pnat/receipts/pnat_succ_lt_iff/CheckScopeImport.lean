import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.succPNat_lt_succPNat, ``Peanlib.PNatScope.nat_succPNat_lt_succPNat), (``Nat.succPNat_strictMono, ``Peanlib.PNatScope.nat_succPNat_strictMono), (``PNat.natPred_lt_natPred, ``Peanlib.PNatScope.pnat_natPred_lt_natPred), (``PNat.natPred_strictMono, ``Peanlib.PNatScope.pnat_natPred_strictMono)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
