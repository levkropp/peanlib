import Mathlib.NumberTheory.Padics.PadicVal.Defs
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
set_option linter.deprecated false
#check @padicValNat_def'
#check @padicValNat.maxPowDiv_eq_multiplicity
run_cmd liftTermElabM do
  let env ← getEnv
  for src in [`padicValNat_def',`padicValNat.maxPowDiv_eq_multiplicity] do
    let some (.thmInfo raw) := env.find? src | throwError "original source missing"
    let mut rawDeps : Array String := #[]
    for c in raw.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
    IO.println (toJson (src.toString,rawDeps)).compress

