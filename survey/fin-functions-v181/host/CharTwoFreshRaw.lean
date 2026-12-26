import CharTwoCast
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def depPath (env : Environment) (target : Name) (seen : NameSet) (queue : List Name) : Bool :=
  match queue with
  | [] => false
  | n :: ns =>
    if n == target then true
    else if seen.contains n then depPath env target seen ns
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v => v.getUsedConstants.toList)).getD []
      depPath env target (seen.insert n) (next ++ ns)
run_cmd liftTermElabM do
  let env ← getEnv
  let src := `CharTwo.natCast_cases
  let dst := `Peanlib.CharTwoCast.exact_natCast_cases
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let checked := dst ++ `verifiedRaw
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CharTwoCast.exact_natCast_cases



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `CharTwo.natCast_eq_mod
  let dst := `Peanlib.CharTwoCast.exact_natCast_eq_mod
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let checked := dst ++ `verifiedRaw
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CharTwoCast.exact_natCast_eq_mod



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `CharTwo.ofNat_eq_mod
  let dst := `Peanlib.CharTwoCast.exact_ofNat_eq_mod
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let checked := dst ++ `verifiedRaw
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CharTwoCast.exact_ofNat_eq_mod



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `CharTwo.intCast_eq_mod
  let dst := `Peanlib.CharTwoCast.exact_intCast_eq_mod
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let checked := dst ++ `verifiedRaw
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CharTwoCast.exact_intCast_eq_mod



run_cmd liftTermElabM do
  let env ← getEnv
  let src := `CharTwo.intCast_cases
  let dst := `Peanlib.CharTwoCast.exact_intCast_cases
  let some (.thmInfo raw) := env.find? src | throwError "missing actual source declaration"
  let some (.thmInfo clean) := env.find? dst | throwError "missing exact proof declaration"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "full composed graph absent"
  if depPath env src {} depsQueue then throwError "source theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel source type mismatch"
  let checked := dst ++ `verifiedRaw
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CharTwoCast.exact_intCast_cases




