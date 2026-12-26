import GroupedPort_136e336d9330b803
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
  let source := `Fin.cycleRange_of_gt
  let proof := `Peanlib.FinFunctionExact.exact_7882c253f748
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
  unless rawDeps == #["Quot.sound","propext","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_7882c253f748

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_of_le
  let proof := `Peanlib.FinFunctionExact.exact_183b3e6481fd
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
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_183b3e6481fd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.coe_cycleRange_of_le
  let proof := `Peanlib.FinFunctionExact.exact_be179790be4a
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
  unless rawDeps == #["Quot.sound","propext","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_be179790be4a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_of_lt
  let proof := `Peanlib.FinFunctionExact.exact_6c84ae13d0af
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
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_6c84ae13d0af

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.coe_cycleRange_of_lt
  let proof := `Peanlib.FinFunctionExact.exact_fa43186d19f6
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
  unless rawDeps == #["Quot.sound","propext","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_fa43186d19f6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_of_eq
  let proof := `Peanlib.FinFunctionExact.exact_bae6e61469a0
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
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_bae6e61469a0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_self
  let proof := `Peanlib.FinFunctionExact.exact_2343e5abe96c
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
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_2343e5abe96c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_apply
  let proof := `Peanlib.FinFunctionExact.exact_04713201cccc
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
  unless rawDeps == #["propext","Quot.sound","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_04713201cccc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Fin.cycleRange_succAbove
  let proof := `Peanlib.FinFunctionExact.exact_4c7c035db2cf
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
  unless rawDeps == #["Quot.sound","propext","Classical.choice"] do throwError "raw source dependency mismatch"
  unless !rawDeps.isEmpty do throwError "raw dependency list unexpectedly empty"
  let assignment := Expr.letE `checked raw.type proofExpr (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "kernel rejected raw typed assignment"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FinFunctionExact.exact_4c7c035db2cf
