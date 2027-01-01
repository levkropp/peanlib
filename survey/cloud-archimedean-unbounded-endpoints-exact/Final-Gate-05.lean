import UnboundedPort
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
  let src := `PredOrder.forall_ne_top_iff
  let dst := `Peanlib.CloudArchUnbounded.forallPredNontop
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  for forbidden in #[`StrictMono.not_bddAbove_range_of_isSuccArchimedean, `StrictMono.not_bddBelow_range_of_isPredArchimedean, `StrictAnti.not_bddAbove_range_of_isSuccArchimedean, `StrictAnti.not_bddBelow_range_of_isPredArchimedean, `SuccOrder.forall_ne_bot_iff, `PredOrder.forall_ne_top_iff] do
    if sourceOccurs env forbidden [dst] then throwError "original proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  unless rawDeps.isEmpty do throwError "raw dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.CloudArchUnbounded.forallPredNontopFreshRaw, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.CloudArchUnbounded.forallPredNontopFreshRaw).isEmpty do throwError "fresh raw declaration depends on axioms"

#print axioms Peanlib.CloudArchUnbounded.forallPredNontop
#print axioms Peanlib.CloudArchUnbounded.forallPredNontopFreshRaw
