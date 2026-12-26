import GroupedPort
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.mersenne_int_pos
  let proof := `Peanlib.ScopeListSum.scopeExact_modulus_pos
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_modulus_pos

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.mersenne_int_ne_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_modulus_nezero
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_modulus_nezero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.sMod_nonneg
  let proof := `Peanlib.ScopeListSum.scopeExact_nonneg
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nonneg

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.sMod_mod
  let proof := `Peanlib.ScopeListSum.scopeExact_mod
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_mod

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.sMod_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_lt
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_lt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `LucasLehmer.norm_num_ext.sModNat_eq_sMod
  let proof := `Peanlib.ScopeListSum.scopeExact_nat_eq_int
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
  unless rawDeps == #["propext"] do throwError "actual source dependency mismatch"
  let assignment := Expr.letE `checked raw.type (mkConst proof) (.bvar 0) false
  let .ok _ := Kernel.check env {} assignment | throwError "actual raw typed assignment rejected"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nat_eq_int
