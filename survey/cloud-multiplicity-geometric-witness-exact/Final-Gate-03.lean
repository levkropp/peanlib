import MultiplicityGeomPort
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
  let src := `sq_dvd_add_pow_sub_sub
  let dst := `Peanlib.CloudMultiplicityGeom.squareDvdTaylor
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if ([`dvd_geom_sum₂_iff_of_dvd_sub,`dvd_geom_sum₂_iff_of_dvd_sub',`dvd_geom_sum₂_self,`sq_dvd_add_pow_sub_sub,`not_dvd_geom_sum₂,`odd_sq_dvd_geom_sum₂_sub]).any (fun n => sourceOccurs env n [dst]) then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  unless rawDeps.isEmpty do throwError "raw dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.CloudMultiplicityGeom.squareDvdTaylorFreshRaw, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.CloudMultiplicityGeom.squareDvdTaylorFreshRaw).isEmpty do throwError "fresh raw declaration depends on axioms"

#print axioms Peanlib.CloudMultiplicityGeom.squareDvdTaylor
#print axioms Peanlib.CloudMultiplicityGeom.squareDvdTaylorFreshRaw
