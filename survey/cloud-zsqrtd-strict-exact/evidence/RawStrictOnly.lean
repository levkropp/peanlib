import Mathlib.NumberTheory.Zsqrtd.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
 let env←getEnv
 let source := `Zsqrtd.instIsStrictOrderedRingCastInt
 let some (.thmInfo raw):=env.find? source | throwError "actual source theorem missing"
 let mut rawDeps:Array String:=#[]
 for c in raw.type.getUsedConstants do
  for ax in ←collectAxioms c do
   unless rawDeps.contains ax.toString do rawDeps:=rawDeps.push ax.toString
 IO.println (toJson rawDeps).compress
 logInfo m!"{← Lean.Meta.ppExpr raw.type}"
