import Mathlib.NumberTheory.BernoulliPolynomials
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
#check @Polynomial.coeff_bernoulli
run_cmd liftTermElabM do
  let raw ← getConstInfo `Polynomial.coeff_bernoulli
  let mut deps:Array Name:=#[]
  for c in raw.type.getUsedConstants do
    for a in ←collectAxioms c do
      unless deps.contains a do deps:=deps.push a
  IO.println (toJson (deps.map Name.toString)).compress
