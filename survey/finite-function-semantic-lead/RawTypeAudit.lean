import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @Fin.accumulate_injective
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Fin.accumulate_injective | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected raw original source dependency set"
  IO.println (toJson rawDeps).compress
