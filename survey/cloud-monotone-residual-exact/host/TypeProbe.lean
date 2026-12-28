import MonotoneResidual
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
  let src := `Monotone.ne_of_lt_of_lt_nat
  let dst := `Peanlib.MonotoneResidual.monotone_ne_nat
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Antitone.ne_of_lt_of_lt_nat
  let dst := `Peanlib.MonotoneResidual.antitone_ne_nat
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Monotone.ne_of_lt_of_lt_int
  let dst := `Peanlib.MonotoneResidual.monotone_ne_int
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Antitone.ne_of_lt_of_lt_int
  let dst := `Peanlib.MonotoneResidual.antitone_ne_int
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `StrictMono.add_le_nat
  let dst := `Peanlib.MonotoneResidual.strictMono_add_le_nat
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.stabilises_of_monotone
  let dst := `Peanlib.MonotoneResidual.nat_stabilises_of_monotone
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Nat.stabilises_of_antitone
  let dst := `Peanlib.MonotoneResidual.nat_stabilises_of_antitone
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let saved := (← collectAxioms dst).map Name.toString
  let eq := match Kernel.isDefEq env {} raw.type ct with | .ok b => b | _ => false
  let pa := sourceOccurs env `Replay.exportedNegative [dst]
  let circular:=sourceOccurs env src [dst]
  IO.println ((Json.mkObj [("source",toJson src.toString),("raw",toJson rawDeps),("saved",toJson saved),("defeq",toJson eq),("pa",toJson pa),("circular",toJson circular)]).compress)

