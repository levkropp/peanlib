import DiophCompositionPort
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
  let src := `Dioph.diophFn_vec_comp1
  let dst := `Peanlib.CloudDiophPolynomial.composeVecOne
  let some (.thmInfo raw) := env.find? src | throwError "source missing"
  let some (.thmInfo clean) := env.find? dst | throwError "proof missing"
  unless raw.levelParams.length==clean.levelParams.length do throwError "universe arity mismatch"
  let lev:=raw.levelParams.map Level.param
  let proofExpr:=mkConst dst lev
  let ct:=clean.type.instantiateLevelParams clean.levelParams lev
  unless sourceOccurs env `Replay.exportedNegative [dst] && sourceOccurs env `Replay.verified [dst] do throwError "formal PA proof lineage missing"
  for forbidden in #[`Dioph.diophFn_vec_comp1, `Dioph.diophFn_comp1, `Dioph.diophPFun_comp1, `Dioph.dioph_comp2, `Dioph.abs_poly_dioph, `Dioph.proj_dioph, `Dioph.const_dioph, `Dioph.inter, `Dioph.union, `Dioph.DiophList.forall, `Dioph.add_dioph, `Dioph.mul_dioph, `Dioph.eq_dioph, `Dioph.le_dioph, `Dioph.lt_dioph, `Dioph.dvd_dioph, `Dioph.ne_dioph, `Dioph.sub_dioph, `Dioph.reindex_dioph, `Dioph.ex_dioph, `Dioph.ex1_dioph, `Dioph.of_no_dummies, `Dioph.diophFn_comp2, `Poly.map, `Poly.sumsq_eq_zero, `Poly.ext, `Int.natAbs_eq_iff_mul_self_eq, `Int.sub_eq_zero] do
    if sourceOccurs env forbidden [dst] then throwError "original proof occurs transitively including opaque values"
  unless (← collectAxioms dst).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let .ok true := Kernel.isDefEq env {} raw.type ct | throwError "kernel source type mismatch"
  IO.println ((toJson rawDeps).compress)
  let .ok _ := Kernel.check env {} (Expr.letE `checked raw.type proofExpr (.bvar 0) false) | throwError "fresh source typed assignment rejected"
#print axioms Peanlib.CloudDiophPolynomial.composeVecOne
