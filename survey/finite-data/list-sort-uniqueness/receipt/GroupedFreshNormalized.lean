import GroupedPort
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
set_option linter.unusedVariables false
partial def peanlibSourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then peanlibSourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v=>v.getUsedConstants.toList)).getD []
      peanlibSourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.sortedLT_of_nodup
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_strict_nodup
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LE_strict_nodup

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_iff_nodup_and_sortedLE
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_nodup_weak
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_nodup_weak

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.eq_of_sortedLE
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_perm_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LE_perm_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Subset.antisymm_of_sortedLT
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_subset_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_subset_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.eq_of_mem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_mem_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_mem_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sublist_of_subperm_of_sortedLE
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_subperm
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LE_subperm

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.sortedGT_of_nodup
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_strict_nodup
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GE_strict_nodup

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_iff_nodup_and_sortedGE
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_nodup_weak
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_nodup_weak

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.eq_of_sortedGE
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_perm_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GE_perm_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Subset.antisymm_of_sortedGT
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_subset_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_subset_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.eq_of_mem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_mem_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_mem_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sublist_of_subperm_of_sortedGE
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_subperm
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GE_subperm

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Perm.eq_reverse_of_sortedLE_of_sortedGE
  let proof := `Peanlib.ScopeListSum.scopeExact_perm_rev
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_perm_rev

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.eq_reverse_of_mem_iff_of_sortedGT
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_mem_rev
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_mem_rev

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.getElem_le_getElem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_le_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_le_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.getElem_lt_getElem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_lt_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LT_lt_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.eq_reverse_of_mem_iff_of_sortedLT
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_mem_rev
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_mem_rev

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.getElem_le_getElem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_le_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_le_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.getElem_lt_getElem_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_lt_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GT_lt_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_insertionSort
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_sort_insertion
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_LE_sort_insertion

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_insertionSort
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_sort_insertion
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  if peanlibSourceOccurs env source clean.value.getUsedConstants.toList then throwError "actual source theorem used transitively (opaque-inclusive)"
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_GE_sort_insertion
