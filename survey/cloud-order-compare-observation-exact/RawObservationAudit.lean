import Mathlib.Order.Compare
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.inj
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.eq_lt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.eq_eq
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.eq_gt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.ne_lt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Ordering.Compares.ne_gt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
