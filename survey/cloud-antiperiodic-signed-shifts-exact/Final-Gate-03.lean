import SignedAntiPort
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
  let src := `Function.Antiperiodic.add_int_mul_eq
  let dst := `Peanlib.CloudSignedAnti.antiAddIntMul
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  for forbidden in #[`Function.Antiperiodic.add_zsmul_eq, `Function.Antiperiodic.sub_zsmul_eq, `Function.Antiperiodic.zsmul_sub_eq, `Function.Antiperiodic.add_int_mul_eq, `Function.Antiperiodic.sub_int_mul_eq, `Function.Antiperiodic.int_mul_sub_eq] do
    if sourceOccurs env forbidden [dst] then throwError "original proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  unless rawDeps == #["propext","Quot.sound"] do throwError "unexpected original type dependencies"
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
#print axioms Peanlib.CloudSignedAnti.antiAddIntMul
