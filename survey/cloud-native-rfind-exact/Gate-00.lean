import RfindPort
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
  let src := `Nat.rfind_dom'
  let dst := `Peanlib.Rfind.domainInclusive
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.certificate [dst] && sourceOccurs env `Replay.verified [dst] && sourceOccurs env `Replay.arithmetic [dst] do throwError "PA proof lineage missing"
  for forbidden in #[`Nat.rfind_spec, `Nat.rfind_min, `Nat.rfind_dom, `Nat.rfind_dom', `Nat.mem_rfind, `Nat.rfind_min', `Nat.rfind_zero_none, `Nat.rfindOpt_spec, `Nat.rfindOpt_dom, `Nat.rfindOpt_mono] do
    if sourceOccurs env forbidden [dst] then throwError "original proof occurs transitively (including opaque values): {forbidden}"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "unexpected raw source axes"
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  addDecl (.thmDecl {name := `Peanlib.Rfind.domainInclusiveFreshRaw, levelParams := raw.levelParams, type := raw.type, value := proofExpr})
  unless (← collectAxioms `Peanlib.Rfind.domainInclusiveFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
#print axioms Peanlib.Rfind.domainInclusive
#print axioms Peanlib.Rfind.domainInclusiveFreshRaw
