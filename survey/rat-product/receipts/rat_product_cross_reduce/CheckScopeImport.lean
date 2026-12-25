import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``Rat.mul_eq_mkRat, ``Peanlib.RatProductScope.mul_eq_mkRat), (``Rat.mul_num, ``Peanlib.RatProductScope.mul_num), (``Rat.mul_den, ``Peanlib.RatProductScope.mul_den), (``Rat.den_mul_den_eq_den_mul_gcd, ``Peanlib.RatProductScope.den_mul_den_eq_den_mul_gcd), (``Rat.num_mul_num_eq_num_mul_gcd, ``Peanlib.RatProductScope.num_mul_num_eq_num_mul_gcd), (``Rat.mul_self_num, ``Peanlib.RatProductScope.mul_self_num), (``Rat.mul_self_den, ``Peanlib.RatProductScope.mul_self_den), (``Rat.mul_num_den', ``Peanlib.RatProductScope.mul_num_den), (``NNRat.mul_def, ``Peanlib.RatProductScope.nn_mul_def), (``NNRat.mul_num, ``Peanlib.RatProductScope.nn_mul_num), (``NNRat.mul_den, ``Peanlib.RatProductScope.nn_mul_den), (``NNRat.den_mul_den_eq_den_mul_gcd, ``Peanlib.RatProductScope.nn_den_mul_den_eq_den_mul_gcd), (``NNRat.num_mul_num_eq_num_mul_gcd, ``Peanlib.RatProductScope.nn_num_mul_num_eq_num_mul_gcd)]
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

#print axioms Peanlib.RatProductScope.mul_eq_mkRat
#print axioms Peanlib.RatProductScope.mul_num
#print axioms Peanlib.RatProductScope.mul_den
#print axioms Peanlib.RatProductScope.den_mul_den_eq_den_mul_gcd
#print axioms Peanlib.RatProductScope.num_mul_num_eq_num_mul_gcd
#print axioms Peanlib.RatProductScope.mul_self_num
#print axioms Peanlib.RatProductScope.mul_self_den
#print axioms Peanlib.RatProductScope.mul_num_den
#print axioms Peanlib.RatProductScope.nn_mul_def
#print axioms Peanlib.RatProductScope.nn_mul_num
#print axioms Peanlib.RatProductScope.nn_mul_den
#print axioms Peanlib.RatProductScope.nn_den_mul_den_eq_den_mul_gcd
#print axioms Peanlib.RatProductScope.nn_num_mul_num_eq_num_mul_gcd
