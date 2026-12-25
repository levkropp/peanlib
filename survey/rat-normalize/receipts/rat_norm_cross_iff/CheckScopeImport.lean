import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``NNRat.divNat_inj, ``Peanlib.RatNormalizeScope.divNat_inj), (``NNRat.num_divNat_den, ``Peanlib.RatNormalizeScope.num_divNat_den), (``NNRat.natCast_eq_divNat, ``Peanlib.RatNormalizeScope.natCast_eq_divNat), (``NNRat.divNat_mul_left, ``Peanlib.RatNormalizeScope.divNat_mul_left), (``NNRat.divNat_mul_right, ``Peanlib.RatNormalizeScope.divNat_mul_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← withTransparency .all (isDefEq original.type saved.type) do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    let env ← getEnv
    let some (.thmInfo raw) := env.find? source | throwError "source missing"
    let some (.thmInfo clean) := env.find? dest | throwError "proof missing"
    if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
    unless clean.value.getUsedConstants.contains `Replay.arithmetic do throwError "PA export missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel rejected exact type conversion"
    let assignment := Expr.letE `checked raw.type (mkConst dest) (.bvar 0) false
    let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected original-type assignment"
    IO.println s!"RAW_TYPE_DEPS {source} {(toJson rawDeps).compress}"
    logInfo m!"PA exact source type zero axioms: {source}"

#print axioms Peanlib.RatNormalizeScope.divNat_inj
#print axioms Peanlib.RatNormalizeScope.num_divNat_den
#print axioms Peanlib.RatNormalizeScope.natCast_eq_divNat
#print axioms Peanlib.RatNormalizeScope.divNat_mul_left
#print axioms Peanlib.RatNormalizeScope.divNat_mul_right
