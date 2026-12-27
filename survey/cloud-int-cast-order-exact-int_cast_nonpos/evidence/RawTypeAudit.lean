import Mathlib.Algebra.Order.Ring.Cast
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_mono
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_nonneg
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_nonneg_iff
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_le
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_strictMono
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_lt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_nonpos
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_pos
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_lt_zero
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_min
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_max
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_abs
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_one_le_of_pos
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_le_neg_one_of_neg
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.cast_le_neg_one_or_one_le_cast_of_ne_zero
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Int.nneg_mul_add_sq_of_abs_le_one
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let mut ds : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless ds.contains ax.toString do ds := ds.push ax.toString
  IO.println (toJson (source.toString,ds)).compress
