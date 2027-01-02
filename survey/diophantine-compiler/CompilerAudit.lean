import DiophCompiler
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
partial def deps (env:Environment) (todo:List Name) (seen:NameSet:={}) : NameSet :=
  match todo with
  | []=>seen
  | n::rest=>if seen.contains n then deps env rest seen else
    let dl:=match env.find? n with
      | none=>[]
      | some c=>c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque:=true)).map (fun v:Expr=>v.getUsedConstants.toList)).getD []
    deps env (dl++rest) (seen.insert n)
run_cmd liftTermElabM do
  let env ← getEnv
  for proof in [`Peanlib.DiophCompiler.Expr.compile,`Peanlib.DiophCompiler.Formula.compile,`Peanlib.DiophCompiler.Expr.compileAs,`Peanlib.DiophCompiler.Formula.compileAs] do
    let closure:=deps env [proof]
    unless (← collectAxioms proof).isEmpty do throwError "compiler depends on axioms"
    for root in [`Replay.exportedNegative,`Replay.verified,`QuotRemReplay.exportedNegative,`QuotRemReplay.verified,`PellMatReplay.exportedNegative,`PellMatReplay.verified,`PellPowReplay.exportedNegative,`PellPowReplay.verified] do
      unless closure.contains root do throwError "compiler lost actual PA root {root}"
    for forbidden in [`Dioph.pell_dioph,`Dioph.xn_dioph,`Dioph.pow_dioph,`Pell.matiyasevic,`Pell.eq_pow_of_pell,`Dioph.add_dioph,`Dioph.sub_dioph,`Dioph.mul_dioph,`Dioph.div_dioph,`Dioph.mod_dioph,`Dioph.modEq_dioph,`Dioph.inter,`Dioph.union] do
      if closure.contains forbidden then throwError "original source proof used: {forbidden}"
    IO.println s!"{proof}: zero axioms, four actual PA roots reached, no original Mathlib source proof"
#print axioms Peanlib.DiophCompiler.Expr.compile
#print axioms Peanlib.DiophCompiler.Formula.compile
#print axioms Peanlib.DiophCompiler.positiveDivisorGraph

#print axioms Peanlib.DiophCompiler.Expr.compileAs
#print axioms Peanlib.DiophCompiler.Formula.compileAs
#print axioms Peanlib.DiophCompiler.bezoutWitnessGraph
