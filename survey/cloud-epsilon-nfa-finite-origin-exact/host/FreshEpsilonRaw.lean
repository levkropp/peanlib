import EpsilonPath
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
  let src := `εNFA.evalFrom_append_singleton
  let dst := `Peanlib.FiniteEpsilonPath.evalConcat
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
  let checkedName := `Peanlib.FiniteEpsilonPath.RawChecked0
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FiniteEpsilonPath.evalConcat

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `εNFA.eval_append_singleton
  let dst := `Peanlib.FiniteEpsilonPath.evalSnoc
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
  let checkedName := `Peanlib.FiniteEpsilonPath.RawChecked1
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FiniteEpsilonPath.evalSnoc

run_cmd liftTermElabM do
  let env ← getEnv
  let src := `εNFA.mem_evalFrom_iff_exists
  let dst := `Peanlib.FiniteEpsilonPath.finiteOrigin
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
  let checkedName := `Peanlib.FiniteEpsilonPath.RawChecked2
  addDecl (.thmDecl {name:=checkedName,levelParams:=raw.levelParams,type:=raw.type,value:=proofExpr})
  unless (← collectAxioms checkedName).isEmpty do throwError "fresh raw declaration gained an axiom"
  IO.println ((toJson rawDeps).compress)
#print axioms Peanlib.FiniteEpsilonPath.finiteOrigin

