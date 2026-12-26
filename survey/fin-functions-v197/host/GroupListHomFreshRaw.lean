import ListHomFold
import Mathlib.Algebra.BigOperators.Fin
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
  let src := `List.prod_hom
  let dst := `Peanlib.ListHomFold.exact_prod_hom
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_hom

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_hom_nonempty
  let dst := `Peanlib.ListHomFold.exact_prod_hom_nonempty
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_hom_nonempty

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_hom₂
  let dst := `Peanlib.ListHomFold.exact_prod_hom₂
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_hom₂

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_hom₂_nonempty
  let dst := `Peanlib.ListHomFold.exact_prod_hom₂_nonempty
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_hom₂_nonempty

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_map_mul
  let dst := `Peanlib.ListHomFold.exact_prod_map_mul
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_map_mul

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_map_hom
  let dst := `Peanlib.ListHomFold.exact_prod_map_hom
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_map_hom

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_range_succ
  let dst := `Peanlib.ListHomFold.exact_prod_range_succ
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_range_succ

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.prod_range_succ'
  let dst := `Peanlib.ListHomFold.exact_prod_range_succ'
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_prod_range_succ'

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_hom
  let dst := `Peanlib.ListHomFold.exact_sum_hom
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_hom

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_hom_nonempty
  let dst := `Peanlib.ListHomFold.exact_sum_hom_nonempty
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_hom_nonempty

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_hom₂
  let dst := `Peanlib.ListHomFold.exact_sum_hom₂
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_hom₂

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_hom₂_nonempty
  let dst := `Peanlib.ListHomFold.exact_sum_hom₂_nonempty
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_hom₂_nonempty

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_map_add
  let dst := `Peanlib.ListHomFold.exact_sum_map_add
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_map_add

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_map_hom
  let dst := `Peanlib.ListHomFold.exact_sum_map_hom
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_map_hom

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_range_succ
  let dst := `Peanlib.ListHomFold.exact_sum_range_succ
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_range_succ

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.sum_range_succ'
  let dst := `Peanlib.ListHomFold.exact_sum_range_succ'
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_sum_range_succ'

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `map_list_prod
  let dst := `Peanlib.ListHomFold.exact_map_list_prod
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_map_list_prod

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `MonoidHom.map_list_prod
  let dst := `Peanlib.ListHomFold.exact_monoidHom_map_list_prod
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_monoidHom_map_list_prod

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `map_list_sum
  let dst := `Peanlib.ListHomFold.exact_map_list_sum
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_map_list_sum

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `AddMonoidHom.map_list_sum
  let dst := `Peanlib.ListHomFold.exact_addMonoidHom_map_list_sum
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
  unless rawDeps.isEmpty do throwError "unexpected nonempty raw dependencies"
  let checked := dst ++ `verifiedRaw
  addDecl (.thmDecl {name:=checked,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "fresh raw theorem axioms"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.ListHomFold.exact_addMonoidHom_map_list_sum
