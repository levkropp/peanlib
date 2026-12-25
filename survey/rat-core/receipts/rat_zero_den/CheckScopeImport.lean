import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.zero_of_num_zero, ``Peanlib.RatCoreScope.zero_of_num_zero), (``Rat.zero_iff_num_zero, ``Peanlib.RatCoreScope.zero_iff_num_zero), (``Rat.num_ne_zero, ``Peanlib.RatCoreScope.num_ne_zero), (``Rat.mk'_zero, ``Peanlib.RatCoreScope.mk_zero), (``NNRat.num_ne_zero, ``Peanlib.RatCoreScope.nn_num_ne_zero), (``NNRat.coe_eq_zero, ``Peanlib.RatCoreScope.nn_coe_eq_zero), (``NNRat.coe_ne_zero, ``Peanlib.RatCoreScope.nn_coe_ne_zero)]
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

#print axioms Peanlib.RatCoreScope.zero_of_num_zero
#print axioms Peanlib.RatCoreScope.zero_iff_num_zero
#print axioms Peanlib.RatCoreScope.num_ne_zero
#print axioms Peanlib.RatCoreScope.mk_zero
#print axioms Peanlib.RatCoreScope.nn_num_ne_zero
#print axioms Peanlib.RatCoreScope.nn_coe_eq_zero
#print axioms Peanlib.RatCoreScope.nn_coe_ne_zero
