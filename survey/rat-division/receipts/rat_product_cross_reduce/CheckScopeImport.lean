import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.div_def', ``Peanlib.RatDivisionScope.div_def), (``Rat.intCast_div_eq_divInt, ``Peanlib.RatDivisionScope.intCast_div_eq_divInt), (``Rat.natCast_div_eq_divInt, ``Peanlib.RatDivisionScope.natCast_div_eq_divInt), (``Rat.num_div_eq_of_coprime, ``Peanlib.RatDivisionScope.num_div_eq_of_coprime), (``Rat.den_div_eq_of_coprime, ``Peanlib.RatDivisionScope.den_div_eq_of_coprime), (``Rat.div_int_inj, ``Peanlib.RatDivisionScope.div_int_inj), (``Rat.exists_eq_mul_div_num_and_eq_mul_div_den, ``Peanlib.RatDivisionScope.exists_eq_mul_div_num_and_eq_mul_div_den), (``Rat.den_div_intCast_eq_one_iff, ``Peanlib.RatDivisionScope.den_div_intCast_eq_one_iff), (``Rat.den_div_natCast_eq_one_iff, ``Peanlib.RatDivisionScope.den_div_natCast_eq_one_iff)]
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

#print axioms Peanlib.RatDivisionScope.div_def
#print axioms Peanlib.RatDivisionScope.intCast_div_eq_divInt
#print axioms Peanlib.RatDivisionScope.natCast_div_eq_divInt
#print axioms Peanlib.RatDivisionScope.num_div_eq_of_coprime
#print axioms Peanlib.RatDivisionScope.den_div_eq_of_coprime
#print axioms Peanlib.RatDivisionScope.div_int_inj
#print axioms Peanlib.RatDivisionScope.exists_eq_mul_div_num_and_eq_mul_div_den
#print axioms Peanlib.RatDivisionScope.den_div_intCast_eq_one_iff
#print axioms Peanlib.RatDivisionScope.den_div_natCast_eq_one_iff
