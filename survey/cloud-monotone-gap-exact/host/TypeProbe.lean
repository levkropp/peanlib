import MonotoneGap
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
  let src := `Nat.rel_of_forall_rel_succ_of_le_of_lt
  let dst := `Peanlib.MonotoneGap.nat_rel_of_forall_rel_succ_of_le_of_lt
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
  let src := `Nat.rel_of_forall_rel_succ_of_le_of_le
  let dst := `Peanlib.MonotoneGap.nat_rel_of_forall_rel_succ_of_le_of_le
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
  let src := `Nat.rel_of_forall_rel_succ_of_lt
  let dst := `Peanlib.MonotoneGap.nat_rel_of_forall_rel_succ_of_lt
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
  let src := `Nat.rel_of_forall_rel_succ_of_le
  let dst := `Peanlib.MonotoneGap.nat_rel_of_forall_rel_succ_of_le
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
  let src := `monotone_nat_of_le_succ
  let dst := `Peanlib.MonotoneGap.monotone_nat_of_le_succ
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
  let src := `monotone_add_nat_of_le_succ
  let dst := `Peanlib.MonotoneGap.monotone_add_nat_of_le_succ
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
  let src := `monotoneOn_nat_Ici_of_le_succ
  let dst := `Peanlib.MonotoneGap.monotoneOn_nat_Ici_of_le_succ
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
  let src := `monotone_add_nat_iff_monotoneOn_nat_Ici
  let dst := `Peanlib.MonotoneGap.monotone_add_nat_iff_monotoneOn_nat_Ici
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
  let src := `antitone_nat_of_succ_le
  let dst := `Peanlib.MonotoneGap.antitone_nat_of_succ_le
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
  let src := `antitone_add_nat_of_succ_le
  let dst := `Peanlib.MonotoneGap.antitone_add_nat_of_succ_le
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
  let src := `antitoneOn_nat_Ici_of_succ_le
  let dst := `Peanlib.MonotoneGap.antitoneOn_nat_Ici_of_succ_le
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
  let src := `antitone_add_nat_iff_antitoneOn_nat_Ici
  let dst := `Peanlib.MonotoneGap.antitone_add_nat_iff_antitoneOn_nat_Ici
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
  let src := `strictMono_nat_of_lt_succ
  let dst := `Peanlib.MonotoneGap.strictMono_nat_of_lt_succ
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
  let src := `strictAnti_nat_of_succ_lt
  let dst := `Peanlib.MonotoneGap.strictAnti_nat_of_succ_lt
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
  let src := `Int.rel_of_forall_rel_succ_of_lt
  let dst := `Peanlib.MonotoneGap.int_rel_of_forall_rel_succ_of_lt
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
  let src := `Int.rel_of_forall_rel_succ_of_le
  let dst := `Peanlib.MonotoneGap.int_rel_of_forall_rel_succ_of_le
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
  let src := `monotone_int_of_le_succ
  let dst := `Peanlib.MonotoneGap.monotone_int_of_le_succ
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
  let src := `antitone_int_of_succ_le
  let dst := `Peanlib.MonotoneGap.antitone_int_of_succ_le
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
  let src := `strictMono_int_of_lt_succ
  let dst := `Peanlib.MonotoneGap.strictMono_int_of_lt_succ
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
  let src := `strictAnti_int_of_succ_lt
  let dst := `Peanlib.MonotoneGap.strictAnti_int_of_succ_lt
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
