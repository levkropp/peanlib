import RelSeriesIndexPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @RelSeries.eraseLast_last_rel_last
#check @Peanlib.CloudRelSeriesIndex.eraseLastStep
#print axioms Peanlib.CloudRelSeriesIndex.eraseLastStep
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `RelSeries.eraseLast_last_rel_last | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @RelSeries.last_drop
#check @Peanlib.CloudRelSeriesIndex.lastDropNormalized
#print axioms Peanlib.CloudRelSeriesIndex.lastDropNormalized
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `RelSeries.last_drop | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
