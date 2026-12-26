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
  let source := `List.Vector.map_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_map_nil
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
#print axioms Peanlib.ScopeListSum.scopeExact_map_nil

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.map_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_map_cons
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
#print axioms Peanlib.ScopeListSum.scopeExact_map_cons

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_append
  let proof := `Peanlib.ScopeListSum.scopeExact_toList_append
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
#print axioms Peanlib.ScopeListSum.scopeExact_toList_append

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_drop
  let proof := `Peanlib.ScopeListSum.scopeExact_toList_drop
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
#print axioms Peanlib.ScopeListSum.scopeExact_toList_drop

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_take
  let proof := `Peanlib.ScopeListSum.scopeExact_toList_take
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
#print axioms Peanlib.ScopeListSum.scopeExact_toList_take

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_append_cons_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_get_append_cons_zero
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
#print axioms Peanlib.ScopeListSum.scopeExact_get_append_cons_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_append_cons_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_get_append_cons_succ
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
#print axioms Peanlib.ScopeListSum.scopeExact_get_append_cons_succ

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.append_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_append_nil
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
#print axioms Peanlib.ScopeListSum.scopeExact_append_nil
