import ScopeExact

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let rows : List (Name × Name) := [(``PNat.mod_add_div, ``Peanlib.PNatArithmeticScope.mod_add_div), (``PNat.div_add_mod, ``Peanlib.PNatArithmeticScope.div_add_mod), (``PNat.mod_add_div', ``Peanlib.PNatArithmeticScope.mod_add_div_right), (``PNat.div_add_mod', ``Peanlib.PNatArithmeticScope.div_add_mod_right)]
  for (source, dest) in rows do
    let original ← getConstInfo source
    let saved ← getConstInfo dest
    unless ← isDefEq original.type saved.type do
      throwError "Exact source type mismatch: {source}"
    let ax ← collectAxioms dest
    unless ax.isEmpty do throwError "Axioms in PA-derived alias {dest}: {ax}"
    logInfo m!"PA exact source type zero axioms: {source}"
