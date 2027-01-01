import BinaryOrderedCasts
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
  let src := `PosNum.cast_pos
  let dst := `Peanlib.CloudBinaryOrderedCasts.posPositive
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  if ([`PosNum.one_le_cast,`PosNum.cast_pos,`PosNum.cast_lt,`Num.cast_lt,`Num.cast_inj,`PosNum.cast_le,`Num.cast_le,`ZNum.cast_lt,`ZNum.cast_le,`ZNum.cast_inj,`ZNum.cast_sub]).any (fun n => sourceOccurs env n [dst]) then throwError "source proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  unless rawDeps.isEmpty do throwError "raw dependencies not empty"
  addDecl (.thmDecl {name := `Peanlib.CloudBinaryOrderedCasts.posPositiveFreshRaw, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.CloudBinaryOrderedCasts.posPositiveFreshRaw).isEmpty do throwError "fresh raw declaration depends on axioms"

#print axioms Peanlib.CloudBinaryOrderedCasts.posPositive
#print axioms Peanlib.CloudBinaryOrderedCasts.posPositiveFreshRaw
