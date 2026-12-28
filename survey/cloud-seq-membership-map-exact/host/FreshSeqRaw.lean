import SeqStage2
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
  let src := `Stream'.Seq.mem_cons_of_mem
  let dst := `Peanlib.SeqObservationDraft.consShiftMem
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked0
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqObservationDraft.consShiftMem

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.eq_or_mem_of_mem_cons
  let dst := `Peanlib.SeqObservationDraft.consMemberSplit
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked1
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqObservationDraft.consMemberSplit

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.mem_cons_iff
  let dst := `Peanlib.SeqObservationDraft.consMemberIff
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked2
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqObservationDraft.consMemberIff

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.all_cons
  let dst := `Peanlib.SeqObservationDraft.allCons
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked3
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqObservationDraft.allCons

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.mem_map
  let dst := `Peanlib.SeqMapResidualDraft.mapMember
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked4
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqMapResidualDraft.mapMember

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.exists_of_mem_map
  let dst := `Peanlib.SeqMapResidualDraft.mapOrigin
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked5
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqMapResidualDraft.mapOrigin

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `Stream'.Seq.map_all_iff
  let dst := `Peanlib.SeqMapResidualDraft.allMap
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
  unless rawDeps == #[] do throwError "raw dependency set mismatch"
  let checkedName := `Peanlib.SeqStage2.RawChecked6
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.SeqMapResidualDraft.allMap

