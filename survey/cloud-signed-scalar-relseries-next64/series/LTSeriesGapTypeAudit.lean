import LTSeriesGapPort
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @LTSeries.apply_add_index_le_apply_add_index_nat
#check @Peanlib.CloudLTSeriesGap.natIndexGap
#print axioms Peanlib.CloudLTSeriesGap.natIndexGap
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `LTSeries.apply_add_index_le_apply_add_index_nat | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
#check @LTSeries.apply_add_index_le_apply_add_index_int
#check @Peanlib.CloudLTSeriesGap.intIndexGap
#print axioms Peanlib.CloudLTSeriesGap.intIndexGap
run_cmd liftTermElabM do
  let some c := (← getEnv).find? `LTSeries.apply_add_index_le_apply_add_index_int | throwError "missing"
  let mut raw : Array String := #[]
  for k in c.type.getUsedConstants do
    for ax in ← collectAxioms k do
      unless raw.contains ax.toString do raw := raw.push ax.toString
  IO.println (toJson raw).compress
