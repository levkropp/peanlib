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
  let source := `Ordnode.balanceL_eq_balance
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_eq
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
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_ordnode_balance_left_eq
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.balanceL_eq_balance'
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_prime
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
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_ordnode_balance_left_prime
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_left_prime

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.balanceR_eq_balance'
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_balance_right_prime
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
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_ordnode_balance_right_prime
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_balance_right_prime

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.size_balanceL
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceL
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
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_ordnode_size_balanceL
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceL

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordnode.size_balanceR
  let proof := `Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceR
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
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_ordnode_size_balanceR
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ordnode_size_balanceR
