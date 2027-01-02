import PellPowerDiophPort
import Lean.Util.CollectAxioms
open Lean Elab Command
partial def exactDependencyClosure (env : Environment) (todo : List Name) (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n::rest =>
    if seen.contains n then exactDependencyClosure env rest seen
    else
      let next := match env.find? n with
        | none => []
        | some c => c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).map (fun v => v.getUsedConstants.toList)).getD []
      exactDependencyClosure env (next ++ rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Dioph.pell_dioph
  let proof := `Peanlib.CloudDiophPolynomial.pellDioph
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let closure := exactDependencyClosure env [proof]
  for forbidden in [`Pell.matiyasevic, `Pell.eq_pow_of_pell, `Dioph.pell_dioph, `Dioph.xn_dioph, `Dioph.pow_dioph, `Dioph.modEq_dioph, `Dioph.div_dioph, `Dioph.mod_dioph, `Dioph.abs_poly_dioph, `Dioph.proj_dioph, `Dioph.const_dioph, `Dioph.inter, `Dioph.union, `Dioph.DiophList.forall, `Dioph.add_dioph, `Dioph.mul_dioph, `Dioph.eq_dioph, `Dioph.le_dioph, `Dioph.lt_dioph, `Dioph.dvd_dioph, `Dioph.ne_dioph, `Dioph.sub_dioph, `Dioph.reindex_dioph, `Dioph.ex_dioph, `Dioph.ex1_dioph, `Dioph.of_no_dummies, `Dioph.diophFn_comp2, `Poly.map, `Poly.sumsq_eq_zero, `Poly.ext, `Int.natAbs_eq_iff_mul_self_eq, `Int.sub_eq_zero] do
    if closure.contains forbidden then throwError "opaque-inclusive original source proof used"
  for n in [`Replay.verified,`Replay.exportedNegative,`QuotRemReplay.verified,`QuotRemReplay.exportedNegative,`PellMatReplay.verified,`PellMatReplay.exportedNegative] do
    unless closure.contains n do throwError "actual PA root missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved proof has axioms"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  let lv := raw.levelParams.map Level.param
  unless raw.levelParams.length == clean.levelParams.length do throwError "universe arity changed"
  let .ok true := Kernel.isDefEq env {} raw.type (clean.type.instantiateLevelParams clean.levelParams lv) | throwError "kernel rejected actual source conversion"
  IO.println (toJson rawDeps).compress
  unless rawDeps.isEmpty do throwError "raw source type acquired dependencies"
  addDecl (.thmDecl {name := `Peanlib.CloudDiophPolynomial.pellDiophFreshRaw, levelParams := raw.levelParams, type := raw.type, value := mkConst proof lv})
  unless (← collectAxioms `Peanlib.CloudDiophPolynomial.pellDiophFreshRaw).isEmpty do throwError "fresh raw declaration has axioms"
#print axioms Peanlib.CloudDiophPolynomial.pellDioph
#print axioms Peanlib.CloudDiophPolynomial.pellDiophFreshRaw
