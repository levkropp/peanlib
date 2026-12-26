import GroupedPort_83def592b07b387e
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
  let source := `Multiset.coe_card
  let proof := `Peanlib.FinFunctionExact.exact_c476b390d2d9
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
#print axioms Peanlib.FinFunctionExact.exact_c476b390d2d9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_zero
  let proof := `Peanlib.FinFunctionExact.exact_c269272252fd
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
#print axioms Peanlib.FinFunctionExact.exact_c269272252fd

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_singleton
  let proof := `Peanlib.FinFunctionExact.exact_f81209d110f4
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
#print axioms Peanlib.FinFunctionExact.exact_f81209d110f4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_pair
  let proof := `Peanlib.FinFunctionExact.exact_5396790ff9d5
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
#print axioms Peanlib.FinFunctionExact.exact_5396790ff9d5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_eq_zero
  let proof := `Peanlib.FinFunctionExact.exact_98f57acb8927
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
#print axioms Peanlib.FinFunctionExact.exact_98f57acb8927

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_pos
  let proof := `Peanlib.FinFunctionExact.exact_1b35ece509a6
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
#print axioms Peanlib.FinFunctionExact.exact_1b35ece509a6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_eq_one
  let proof := `Peanlib.FinFunctionExact.exact_3fc09367838f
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
#print axioms Peanlib.FinFunctionExact.exact_3fc09367838f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_eq_two
  let proof := `Peanlib.FinFunctionExact.exact_013a50d3c269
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
#print axioms Peanlib.FinFunctionExact.exact_013a50d3c269

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_eq_three
  let proof := `Peanlib.FinFunctionExact.exact_dc53c7418255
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
#print axioms Peanlib.FinFunctionExact.exact_dc53c7418255

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Multiset.card_eq_four
  let proof := `Peanlib.FinFunctionExact.exact_72896fd29b9e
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
#print axioms Peanlib.FinFunctionExact.exact_72896fd29b9e
