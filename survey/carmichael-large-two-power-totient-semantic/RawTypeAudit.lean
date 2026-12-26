import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Lean.Elab.Command
import Lean.Util.CollectAxioms
open Lean Elab Command
#check @ArithmeticFunction.two_mul_carmichael_two_pow_of_three_le_eq_totient
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `ArithmeticFunction.two_mul_carmichael_two_pow_of_three_le_eq_totient | throwError "raw original source missing"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless rawDeps.size == 3 && rawDeps.contains "propext" && rawDeps.contains "Classical.choice" && rawDeps.contains "Quot.sound" do throwError "unexpected original raw type dependency"
  IO.println (toJson rawDeps).compress



