import ZsqrtdUnitExact
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for n in [`Zsqrtd.norm_eq_one_iff,`Zsqrtd.isUnit_iff_norm_isUnit] do
    let some c:=env.find? n | throwError "missing"
    let mut deps:Array Name := #[]
    for d in c.type.getUsedConstants do
      for ax in ← collectAxioms d do
        unless deps.contains ax do deps:=deps.push ax
    logInfo m!"{n} raw source deps {deps}; type {← ppExpr c.type}"
