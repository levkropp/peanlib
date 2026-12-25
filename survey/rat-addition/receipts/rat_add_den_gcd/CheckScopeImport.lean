import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.add_num_den, ``Peanlib.RatAdditionScope.add_num_den), (``Rat.add_num_den', ``Peanlib.RatAdditionScope.add_num_den_cross), (``Rat.add_den_dvd_lcm, ``Peanlib.RatAdditionScope.add_den_dvd_lcm), (``Rat.add_den_dvd, ``Peanlib.RatAdditionScope.add_den_dvd), (``Rat.add_intCast_den, ``Peanlib.RatAdditionScope.add_intCast_den), (``Rat.intCast_add_den, ``Peanlib.RatAdditionScope.intCast_add_den), (``Rat.add_natCast_den, ``Peanlib.RatAdditionScope.add_natCast_den), (``Rat.natCast_add_den, ``Peanlib.RatAdditionScope.natCast_add_den), (``Rat.add_ofNat_den, ``Peanlib.RatAdditionScope.add_ofNat_den), (``Rat.ofNat_add_den, ``Peanlib.RatAdditionScope.ofNat_add_den), (``NNRat.add_def, ``Peanlib.RatAdditionScope.nn_add_def), (``Rat.sub_den_dvd_lcm, ``Peanlib.RatAdditionScope.sub_den_dvd_lcm), (``Rat.sub_den_dvd, ``Peanlib.RatAdditionScope.sub_den_dvd), (``Rat.substr_num_den', ``Peanlib.RatAdditionScope.substr_num_den_cross), (``Rat.sub_intCast_den, ``Peanlib.RatAdditionScope.sub_intCast_den), (``Rat.intCast_sub_den, ``Peanlib.RatAdditionScope.intCast_sub_den), (``Rat.sub_natCast_den, ``Peanlib.RatAdditionScope.sub_natCast_den), (``Rat.natCast_sub_den, ``Peanlib.RatAdditionScope.natCast_sub_den), (``Rat.sub_ofNat_den, ``Peanlib.RatAdditionScope.sub_ofNat_den), (``Rat.ofNat_sub_den, ``Peanlib.RatAdditionScope.ofNat_sub_den)]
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

#print axioms Peanlib.RatAdditionScope.add_num_den
#print axioms Peanlib.RatAdditionScope.add_num_den_cross
#print axioms Peanlib.RatAdditionScope.add_den_dvd_lcm
#print axioms Peanlib.RatAdditionScope.add_den_dvd
#print axioms Peanlib.RatAdditionScope.add_intCast_den
#print axioms Peanlib.RatAdditionScope.intCast_add_den
#print axioms Peanlib.RatAdditionScope.add_natCast_den
#print axioms Peanlib.RatAdditionScope.natCast_add_den
#print axioms Peanlib.RatAdditionScope.add_ofNat_den
#print axioms Peanlib.RatAdditionScope.ofNat_add_den
#print axioms Peanlib.RatAdditionScope.nn_add_def
#print axioms Peanlib.RatAdditionScope.sub_den_dvd_lcm
#print axioms Peanlib.RatAdditionScope.sub_den_dvd
#print axioms Peanlib.RatAdditionScope.substr_num_den_cross
#print axioms Peanlib.RatAdditionScope.sub_intCast_den
#print axioms Peanlib.RatAdditionScope.intCast_sub_den
#print axioms Peanlib.RatAdditionScope.sub_natCast_den
#print axioms Peanlib.RatAdditionScope.natCast_sub_den
#print axioms Peanlib.RatAdditionScope.sub_ofNat_den
#print axioms Peanlib.RatAdditionScope.ofNat_sub_den
