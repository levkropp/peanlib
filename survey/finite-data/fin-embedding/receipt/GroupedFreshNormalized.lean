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
  let source := `Fin.Embedding.coe_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_f60e24317b50c77a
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
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_f60e24317b50c77a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_55a1426deb5807a2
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_55a1426deb5807a2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.tail_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_4be166acebdb97e9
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_4be166acebdb97e9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_snoc
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_85357c26ff142369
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_85357c26ff142369

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.Embedding.coe_append
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_db64f99ab9e14981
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_db64f99ab9e14981

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Embedding.embFinTwo_apply_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_8171e1a27e12965a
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8171e1a27e12965a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Embedding.embFinTwo_apply_one
  let proof := `Peanlib.ScopeListSum.scopeExact_tuple_skip_8f4b7203aab00934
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
  unless rawDeps == #["propext","Classical.choice","Quot.sound"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tuple_skip_8f4b7203aab00934
