import CycleDomainTransport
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
  let src := `Equiv.Perm.sameCycle_subtypePerm
  let dst := `Peanlib.CycleDomainTransport.exact_sameCycle_subtypePerm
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
#print axioms Peanlib.CycleDomainTransport.exact_sameCycle_subtypePerm

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.sameCycle_extendDomain
  let dst := `Peanlib.CycleDomainTransport.exact_sameCycle_extendDomain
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
#print axioms Peanlib.CycleDomainTransport.exact_sameCycle_extendDomain

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.isCycle_inv
  let dst := `Peanlib.CycleDomainTransport.exact_isCycle_inv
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
#print axioms Peanlib.CycleDomainTransport.exact_isCycle_inv

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycle.conj
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycle_conj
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycle_conj

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycle.extendDomain
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycle_extendDomain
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycle_extendDomain

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.isCycle_iff_sameCycle
  let dst := `Peanlib.CycleDomainTransport.exact_isCycle_iff_sameCycle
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
#print axioms Peanlib.CycleDomainTransport.exact_isCycle_iff_sameCycle

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.isCycleOn_inv
  let dst := `Peanlib.CycleDomainTransport.exact_isCycleOn_inv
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
#print axioms Peanlib.CycleDomainTransport.exact_isCycleOn_inv

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.conj
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_conj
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_conj

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.apply_ne
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_apply_ne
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_apply_ne

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycle.isCycleOn
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycle_isCycleOn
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycle_isCycleOn

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.isCycle_iff_exists_isCycleOn
  let dst := `Peanlib.CycleDomainTransport.exact_isCycle_iff_exists_isCycleOn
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
#print axioms Peanlib.CycleDomainTransport.exact_isCycle_iff_exists_isCycleOn

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.isCycle_subtypePerm
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_isCycle_subtypePerm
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_isCycle_subtypePerm

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.subtypePerm
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_subtypePerm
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_subtypePerm

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.of_pow
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_of_pow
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_of_pow

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.of_zpow
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_of_zpow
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_of_zpow

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Equiv.Perm.IsCycleOn.extendDomain
  let dst := `Peanlib.CycleDomainTransport.exact_IsCycleOn_extendDomain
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
#print axioms Peanlib.CycleDomainTransport.exact_IsCycleOn_extendDomain
