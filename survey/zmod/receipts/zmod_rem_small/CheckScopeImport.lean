import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``ZMod.val_natCast_of_lt, ``Peanlib.ZModScope.val_natCast_of_lt), (``ZMod.val_cast_of_lt, ``Peanlib.ZModScope.val_cast_of_lt), (``ZMod.natCast_zmod_val, ``Peanlib.ZModScope.natCast_zmod_val), (``ZMod.val_add_of_lt, ``Peanlib.ZModScope.val_add_of_lt), (``ZMod.val_mul_of_lt, ``Peanlib.ZModScope.val_mul_of_lt), (``ZMod.val_one, ``Peanlib.ZModScope.val_one)]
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

#print axioms Peanlib.ZModScope.val_natCast_of_lt
#print axioms Peanlib.ZModScope.val_cast_of_lt
#print axioms Peanlib.ZModScope.natCast_zmod_val
#print axioms Peanlib.ZModScope.val_add_of_lt
#print axioms Peanlib.ZModScope.val_mul_of_lt
#print axioms Peanlib.ZModScope.val_one
