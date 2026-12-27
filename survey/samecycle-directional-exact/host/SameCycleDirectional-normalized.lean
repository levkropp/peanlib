import SameCycleDirectional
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
  let src := `Equiv.Perm.SameCycle.of_apply_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_apply_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_apply_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.apply_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_apply_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_apply_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_apply_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_apply_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_apply_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.apply_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_apply_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_apply_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_symm_apply_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_symm_apply_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_symm_apply_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.symm_apply_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_symm_apply_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_symm_apply_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_symm_apply_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_symm_apply_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_symm_apply_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.symm_apply_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_symm_apply_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_symm_apply_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_pow_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_pow_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_pow_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.pow_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_pow_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_pow_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_pow_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_pow_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_pow_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.pow_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_pow_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_pow_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_zpow_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_zpow_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_zpow_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.zpow_left
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_zpow_left
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_zpow_left

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_zpow_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_zpow_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_zpow_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.zpow_right
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_zpow_right
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_zpow_right

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.of_inv
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_of_inv
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_of_inv

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.inv
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_inv
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_inv

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.subtypePerm
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_subtypePerm
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

  if depPath env src {} depsQueue then throwError "original theorem used transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual original source type mismatch"
  unless rawDeps == #["Quot.sound","propext","Classical.choice"] do throwError "raw source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "fresh raw typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_subtypePerm

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.SameCycle.extendDomain
  let dst := `Peanlib.SameCycleDirectional.exact_SameCycle_extendDomain
  let some (.thmInfo raw) := env.find? src | throwError "missing actual original source"
  let some (.thmInfo clean) := env.find? dst | throwError "missing saved native proof"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst dst lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let depsQueue := clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList
  unless depPath env `ReplayModulo.exportedNegative {} depsQueue do throwError "canonical exponent PA arithmetic absent"
  unless depPath env `ReplayExponent.exportedNegative {} depsQueue do throwError "direct exponent PA proof absent"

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
#print axioms Peanlib.SameCycleDirectional.exact_SameCycle_extendDomain
