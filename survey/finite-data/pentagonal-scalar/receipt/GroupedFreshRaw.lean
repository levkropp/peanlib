import GroupedPort
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_def
  let proof := `Peanlib.ScopeListSum.scopeExact_def
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_def
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_def

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_neg
  let proof := `Peanlib.ScopeListSum.scopeExact_neg
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_neg
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_neg

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `natCast_pentagonal
  let proof := `Peanlib.ScopeListSum.scopeExact_cast
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_cast
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cast

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `two_mul_natCast_pentagonal
  let proof := `Peanlib.ScopeListSum.scopeExact_double
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_double
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_double

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `two_mul_natCast_pentagonal_neg
  let proof := `Peanlib.ScopeListSum.scopeExact_double_neg
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_double_neg
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_double_neg

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_injective
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_injective
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_injective

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_lt_pentagonal_neg
  let proof := `Peanlib.ScopeListSum.scopeExact_lt_neg
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_lt_neg
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_lt_neg

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_neg_lt_pentagonal_add_one
  let proof := `Peanlib.ScopeListSum.scopeExact_neg_next
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_neg_next
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_neg_next

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `pentagonal_inj
  let proof := `Peanlib.ScopeListSum.scopeExact_inj
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "actual raw type mismatch"
  unless rawDeps == #[] do throwError "actual source dependency mismatch"
  let checked := `Peanlib.ScopeListSum.freshRaw_inj
  addDecl (.thmDecl {name := checked, levelParams := raw.levelParams, type := raw.type, value := mkConst proof})
  unless (← collectAxioms checked).isEmpty do throwError "actual raw theorem axiom dependency"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_inj
