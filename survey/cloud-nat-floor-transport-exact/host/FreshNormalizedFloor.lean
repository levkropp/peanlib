import NatFloorTransport
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def sourceOccurs (env:Environment) (src:Name) (todo:List Name) (seen:NameSet:= {}) : Bool :=
  match todo with
  | [] => false
  | n::rest =>
    if n=src then true
    else if seen.contains n then sourceOccurs env src rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ (c.value? (allowOpaque := true) |>.map (fun v=>v.getUsedConstants.toList)).getD []
      sourceOccurs env src (next++rest) (seen.insert n)


run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_lt
  let dst := `Peanlib.NatFloorTransport.nat_floor_lt
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_lt

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_lt_one
  let dst := `Peanlib.NatFloorTransport.nat_floor_lt_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_lt_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_eq_iff
  let dst := `Peanlib.NatFloorTransport.nat_floor_eq_iff
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_eq_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_of_floor_lt
  let dst := `Peanlib.NatFloorTransport.nat_lt_of_floor_lt
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_of_floor_lt

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_one_of_floor_lt_one
  let dst := `Peanlib.NatFloorTransport.nat_lt_one_of_floor_lt_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_one_of_floor_lt_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_succ_floor
  let dst := `Peanlib.NatFloorTransport.nat_lt_succ_floor
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_succ_floor

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_floor_add_one
  let dst := `Peanlib.NatFloorTransport.nat_lt_floor_add_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_floor_add_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_ceil
  let dst := `Peanlib.NatFloorTransport.nat_lt_ceil
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_ceil

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_pos
  let dst := `Peanlib.NatFloorTransport.nat_ceil_pos
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_pos

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.add_one_le_ceil_iff
  let dst := `Peanlib.NatFloorTransport.nat_add_one_le_ceil_iff
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_add_one_le_ceil_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.one_le_ceil_iff
  let dst := `Peanlib.NatFloorTransport.nat_one_le_ceil_iff
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_one_le_ceil_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_eq_zero
  let dst := `Peanlib.NatFloorTransport.nat_ceil_eq_zero
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_eq_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_eq_iff
  let dst := `Peanlib.NatFloorTransport.nat_ceil_eq_iff
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_eq_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_le_floor_add_one
  let dst := `Peanlib.NatFloorTransport.nat_ceil_le_floor_add_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_le_floor_add_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_natCast
  let dst := `Peanlib.NatFloorTransport.nat_floor_natCast
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_natCast

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_zero
  let dst := `Peanlib.NatFloorTransport.nat_floor_zero
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_one
  let dst := `Peanlib.NatFloorTransport.nat_floor_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_ofNat
  let dst := `Peanlib.NatFloorTransport.nat_floor_ofNat
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_ofNat

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_of_nonpos
  let dst := `Peanlib.NatFloorTransport.nat_floor_of_nonpos
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_of_nonpos

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_mono
  let dst := `Peanlib.NatFloorTransport.nat_floor_mono
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_mono

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_le_floor
  let dst := `Peanlib.NatFloorTransport.nat_floor_le_floor
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_le_floor

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.le_floor_iff'
  let dst := `Peanlib.NatFloorTransport.nat_le_floor_iff'
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_le_floor_iff'

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_lt'
  let dst := `Peanlib.NatFloorTransport.nat_floor_lt'
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_lt'

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.pos_of_floor_pos
  let dst := `Peanlib.NatFloorTransport.nat_pos_of_floor_pos
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_pos_of_floor_pos

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_of_lt_floor
  let dst := `Peanlib.NatFloorTransport.nat_lt_of_lt_floor
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_of_lt_floor

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_le_of_le
  let dst := `Peanlib.NatFloorTransport.nat_floor_le_of_le
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_le_of_le

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_le_one_of_le_one
  let dst := `Peanlib.NatFloorTransport.nat_floor_le_one_of_le_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_le_one_of_le_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_eq_on_Ico
  let dst := `Peanlib.NatFloorTransport.nat_floor_eq_on_Ico
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_eq_on_Ico

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_eq_on_Ico'
  let dst := `Peanlib.NatFloorTransport.nat_floor_eq_on_Ico'
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_eq_on_Ico'

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_natCast
  let dst := `Peanlib.NatFloorTransport.nat_ceil_natCast
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_natCast

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_zero
  let dst := `Peanlib.NatFloorTransport.nat_ceil_zero
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_one
  let dst := `Peanlib.NatFloorTransport.nat_ceil_one
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_one

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.ceil_ofNat
  let dst := `Peanlib.NatFloorTransport.nat_ceil_ofNat
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_ceil_ofNat

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.lt_of_ceil_lt
  let dst := `Peanlib.NatFloorTransport.nat_lt_of_ceil_lt
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_lt_of_ceil_lt

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.le_of_ceil_le
  let dst := `Peanlib.NatFloorTransport.nat_le_of_ceil_le
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_le_of_ceil_le

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_le_ceil
  let dst := `Peanlib.NatFloorTransport.nat_floor_le_ceil
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_le_ceil

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.floor_lt_ceil_of_lt_of_pos
  let dst := `Peanlib.NatFloorTransport.nat_floor_lt_ceil_of_lt_of_pos
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if sourceOccurs env src [dst] then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  unless rawDeps == #["propext"] do throwError "raw dependency set mismatch"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.NatFloorTransport.nat_floor_lt_ceil_of_lt_of_pos

