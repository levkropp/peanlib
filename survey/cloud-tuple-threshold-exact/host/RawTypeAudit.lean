import Mathlib.Data.Fin.Tuple.Sort
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Tuple.lt_card_le_iff_apply_le_of_monotone
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson (source.toString,rawDeps)).compress)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Tuple.lt_card_ge_iff_apply_ge_of_antitone
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson (source.toString,rawDeps)).compress)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Tuple.lt_card_lt_iff_apply_lt_of_monotone
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson (source.toString,rawDeps)).compress)
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Tuple.lt_card_gt_iff_apply_gt_of_antitone
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  IO.println ((toJson (source.toString,rawDeps)).compress)
