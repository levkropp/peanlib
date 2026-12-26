import Mathlib.Data.Nat.Factorization.PrimePow
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @isPrimePow_iff_factorization_eq_single
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `isPrimePow_iff_factorization_eq_single | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress




