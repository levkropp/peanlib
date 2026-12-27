import CycleFiniteConcrete
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
  let src := `Equiv.Perm.isCycle_swap
  let dst := `Peanlib.CycleFiniteConcrete.exact_isCycle_swap
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "finite index PA arithmetic absent"
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "modular PA orbit proof absent"
  unless depPath env `ReplayMulAdd.exportedNegative {} depsQueue do throwError "arbitrary exponent modular PA proof absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CycleFiniteConcrete.exact_isCycle_swap

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsSwap.isCycle
  let dst := `Peanlib.CycleFiniteConcrete.exact_IsSwap_isCycle
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "finite index PA arithmetic absent"
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "modular PA orbit proof absent"
  unless depPath env `ReplayMulAdd.exportedNegative {} depsQueue do throwError "arbitrary exponent modular PA proof absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CycleFiniteConcrete.exact_IsSwap_isCycle

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.swap_isSwap_iff
  let dst := `Peanlib.CycleFiniteConcrete.exact_swap_isSwap_iff
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "finite index PA arithmetic absent"
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "modular PA orbit proof absent"
  unless depPath env `ReplayMulAdd.exportedNegative {} depsQueue do throwError "arbitrary exponent modular PA proof absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CycleFiniteConcrete.exact_swap_isSwap_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `List.Nodup.isCycleOn_formPerm
  let dst := `Peanlib.CycleFiniteConcrete.exact_Nodup_isCycleOn_formPerm
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "finite index PA arithmetic absent"
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "modular PA orbit proof absent"
  unless depPath env `ReplayMulAdd.exportedNegative {} depsQueue do throwError "arbitrary exponent modular PA proof absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CycleFiniteConcrete.exact_Nodup_isCycleOn_formPerm

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.nodup_of_pairwise_disjoint_cycles
  let dst := `Peanlib.CycleFiniteConcrete.exact_nodup_of_pairwise_disjoint_cycles
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `Replay.exportedNegative {} depsQueue do throwError "finite index PA arithmetic absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.CycleFiniteConcrete.exact_nodup_of_pairwise_disjoint_cycles
