import Mathlib.Data.Nat.Choose.Basic
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Nat.choose_eq_fast_choose
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.choose_eq_fast_choose | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.isEmpty do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress
