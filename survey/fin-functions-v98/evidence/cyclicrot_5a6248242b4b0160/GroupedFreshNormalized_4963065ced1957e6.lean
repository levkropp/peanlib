import GroupedPort_4963065ced1957e6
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
  let source := `List.pmap_prev_eq_rotate_length_sub_one
  let proof := `Peanlib.FinFunctionExact.exact_ea6c74be2680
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
  unless rawDeps == #["propext"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_ea6c74be2680

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.prev_reverse_eq_next
  let proof := `Peanlib.FinFunctionExact.exact_76e96ae26a85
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
  unless rawDeps == #["propext"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_76e96ae26a85

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.next_reverse_eq_prev
  let proof := `Peanlib.FinFunctionExact.exact_fae9eeea185b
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
  unless rawDeps == #["propext"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_fae9eeea185b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.isRotated_next_eq
  let proof := `Peanlib.FinFunctionExact.exact_1f142f92feed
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_1f142f92feed

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.isRotated_prev_eq
  let proof := `Peanlib.FinFunctionExact.exact_a0911937f4fc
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
  unless rawDeps == #["propext","Quot.sound"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_a0911937f4fc
