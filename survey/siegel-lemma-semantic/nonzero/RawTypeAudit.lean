import SiegelAlias
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 100000
#check @Int.Matrix.exists_ne_zero_int_vec_norm_le
#check @Int.Matrix.exists_ne_zero_int_vec_norm_le'
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Int.Matrix.exists_ne_zero_int_vec_norm_le | throwError "actual source missing"
  let lvls := raw.levelParams.map Level.param
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.SiegelNative.RawSource lvls) | throwError "original type mismatch"
  let mut deps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println (toJson (raw.levelParams.map Name.toString,deps)).compress
  IO.println "Actual original Mathlib full polymorphic source type kernel-defeq to RawSource"

run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Int.Matrix.exists_ne_zero_int_vec_norm_le' | throwError "actual source missing"
  let lvls := raw.levelParams.map Level.param
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.SiegelAlias.RawPrimeSource lvls) | throwError "original nonzero source type mismatch"
  let mut deps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println (toJson (raw.levelParams.map Name.toString,deps)).compress
  IO.println "Actual original nonzero-matrix Mathlib full polymorphic source type kernel-defeq to RawPrimeSource"