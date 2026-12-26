import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `legendreSym.quadratic_reciprocity
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"
  let mut deps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless deps.contains a do deps := deps.push a
  IO.println ((toJson (deps.map Name.toString)).compress)
