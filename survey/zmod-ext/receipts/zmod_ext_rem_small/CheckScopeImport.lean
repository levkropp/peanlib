import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.natCast_rightInverse, ``Peanlib.ZModExtScope.natCast_rightInverse), (``ZMod.natCast_zmod_surjective, ``Peanlib.ZModExtScope.natCast_zmod_surjective), (``ZMod.val_eq_one, ``Peanlib.ZModExtScope.val_eq_one), (``ZMod.val_one'', ``Peanlib.ZModExtScope.val_one_ne_one), (``ZMod.val_ofNat_of_lt, ``Peanlib.ZModExtScope.val_ofNat_of_lt), (``ZMod.val_cast_eq_val_of_lt, ``Peanlib.ZModExtScope.val_cast_eq_val_of_lt)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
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

#print axioms Peanlib.ZModExtScope.natCast_rightInverse
#print axioms Peanlib.ZModExtScope.natCast_zmod_surjective
#print axioms Peanlib.ZModExtScope.val_eq_one
#print axioms Peanlib.ZModExtScope.val_one_ne_one
#print axioms Peanlib.ZModExtScope.val_ofNat_of_lt
#print axioms Peanlib.ZModExtScope.val_cast_eq_val_of_lt
