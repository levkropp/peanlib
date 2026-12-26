import GroupedPort_18f68ca68c7b29ed
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option linter.unusedVariables false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? true).map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.inits_append
  let proof := `Peanlib.FinFunctionExact.exact_ff8561c90fc7
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_ff8561c90fc7, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_ff8561c90fc7
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_ff8561c90fc7
#print axioms Peanlib.FinFunctionExact.checked_ff8561c90fc7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.tails_append
  let proof := `Peanlib.FinFunctionExact.exact_9880b694749d
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_9880b694749d, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_9880b694749d
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_9880b694749d
#print axioms Peanlib.FinFunctionExact.checked_9880b694749d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.inits_eq_tails
  let proof := `Peanlib.FinFunctionExact.exact_1056e9cfe8cf
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_1056e9cfe8cf, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_1056e9cfe8cf
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_1056e9cfe8cf
#print axioms Peanlib.FinFunctionExact.checked_1056e9cfe8cf

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.tails_eq_inits
  let proof := `Peanlib.FinFunctionExact.exact_4ad6d4d7bffb
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_4ad6d4d7bffb, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_4ad6d4d7bffb
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_4ad6d4d7bffb
#print axioms Peanlib.FinFunctionExact.checked_4ad6d4d7bffb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.inits_reverse
  let proof := `Peanlib.FinFunctionExact.exact_0c7bec060c51
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_0c7bec060c51, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_0c7bec060c51
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_0c7bec060c51
#print axioms Peanlib.FinFunctionExact.checked_0c7bec060c51

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.tails_reverse
  let proof := `Peanlib.FinFunctionExact.exact_367459d08782
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_367459d08782, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_367459d08782
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_367459d08782
#print axioms Peanlib.FinFunctionExact.checked_367459d08782

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map_reverse_inits
  let proof := `Peanlib.FinFunctionExact.exact_7343b2d6e7d6
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_7343b2d6e7d6, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_7343b2d6e7d6
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_7343b2d6e7d6
#print axioms Peanlib.FinFunctionExact.checked_7343b2d6e7d6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.map_reverse_tails
  let proof := `Peanlib.FinFunctionExact.exact_33924186176d
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "proof missing"
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  if clean.value.getUsedConstants.contains source then throwError "source theorem used as proof"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "PA export missing"
  let proofDeps ← collectAxioms proof
  unless proofDeps.isEmpty do throwError "saved theorem not axiom-free"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "kernel rejected exact type conversion"
  if sourceOccurs env source (clean.type.getUsedConstants.toList ++ clean.value.getUsedConstants.toList) then throwError "original source theorem used transitively as proof"
  unless rawDeps.isEmpty do throwError "raw type dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_33924186176d, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_33924186176d
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_33924186176d
#print axioms Peanlib.FinFunctionExact.checked_33924186176d
