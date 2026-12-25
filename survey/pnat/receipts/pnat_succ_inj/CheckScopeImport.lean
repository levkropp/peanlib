import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Nat.succPNat_inj, ``Peanlib.PNatScope.nat_succPNat_inj), (``Nat.succPNat_injective, ``Peanlib.PNatScope.nat_succPNat_injective), (``PNat.natPred_inj, ``Peanlib.PNatScope.pnat_natPred_inj), (``PNat.natPred_injective, ``Peanlib.PNatScope.pnat_natPred_injective), (``PNat.eq, ``Peanlib.PNatScope.pnat_eq), (``PNat.coe_injective, ``Peanlib.PNatScope.pnat_coe_injective), (``PNat.coe_inj, ``Peanlib.PNatScope.pnat_coe_inj), (``PNat.coe_eq_one_iff, ``Peanlib.PNatScope.pnat_coe_eq_one_iff)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
