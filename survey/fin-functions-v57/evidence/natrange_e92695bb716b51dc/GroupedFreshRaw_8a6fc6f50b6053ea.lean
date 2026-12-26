import GroupedPort_8a6fc6f50b6053ea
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
  let source := `List.length_pos_iff_ne_nil
  let proof := `Peanlib.FinFunctionExact.exact_07eb89e4a90f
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_07eb89e4a90f, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_07eb89e4a90f
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_07eb89e4a90f
#print axioms Peanlib.FinFunctionExact.checked_07eb89e4a90f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.exists_of_length_succ
  let proof := `Peanlib.FinFunctionExact.exact_4741a6f00fb9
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_4741a6f00fb9, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_4741a6f00fb9
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_4741a6f00fb9
#print axioms Peanlib.FinFunctionExact.checked_4741a6f00fb9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_eq_succ_iff
  let proof := `Peanlib.FinFunctionExact.exact_c426e721a2d5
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_c426e721a2d5, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_c426e721a2d5
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_c426e721a2d5
#print axioms Peanlib.FinFunctionExact.checked_c426e721a2d5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_injective_iff
  let proof := `Peanlib.FinFunctionExact.exact_dfd7b59e73e1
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_dfd7b59e73e1, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_dfd7b59e73e1
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_dfd7b59e73e1
#print axioms Peanlib.FinFunctionExact.checked_dfd7b59e73e1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_injective
  let proof := `Peanlib.FinFunctionExact.exact_816c1fccb9f0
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_816c1fccb9f0, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_816c1fccb9f0
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_816c1fccb9f0
#print axioms Peanlib.FinFunctionExact.checked_816c1fccb9f0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_eq_two
  let proof := `Peanlib.FinFunctionExact.exact_5668c7f8c07a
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_5668c7f8c07a, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_5668c7f8c07a
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_5668c7f8c07a
#print axioms Peanlib.FinFunctionExact.checked_5668c7f8c07a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_eq_two'
  let proof := `Peanlib.FinFunctionExact.exact_a7955554a033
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_a7955554a033, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_a7955554a033
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_a7955554a033
#print axioms Peanlib.FinFunctionExact.checked_a7955554a033

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_eq_three
  let proof := `Peanlib.FinFunctionExact.exact_2d2cceff7b0c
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_2d2cceff7b0c, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_2d2cceff7b0c
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_2d2cceff7b0c
#print axioms Peanlib.FinFunctionExact.checked_2d2cceff7b0c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_eq_four
  let proof := `Peanlib.FinFunctionExact.exact_99668b21009e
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
  addDecl (.thmDecl {name := `Peanlib.FinFunctionExact.checked_99668b21009e, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  let checkedDeps ← collectAxioms `Peanlib.FinFunctionExact.checked_99668b21009e
  unless checkedDeps.isEmpty do throwError "raw exact assignment not axiom-free"
#print axioms Peanlib.FinFunctionExact.exact_99668b21009e
#print axioms Peanlib.FinFunctionExact.checked_99668b21009e
