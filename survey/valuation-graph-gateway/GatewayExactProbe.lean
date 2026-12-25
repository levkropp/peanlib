import GatewayCompare
import Mathlib.Data.Nat.MaxPowDiv
import Lean.Util.CollectAxioms
open Lean
run_cmd do
  let env ← getEnv
  for (a,b) in [(`padicValNat,`Peanlib.ValuationView.padicValNat),(`Nat.divMaxPow,`Peanlib.ValuationView.divMaxPow),(`Nat.maxPowDvdDiv,`Peanlib.ValuationView.maxPowDvdDiv)] do
    let .ok true := Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "kernel conversion failed for {a}"
    let raw ← collectAxioms a
    let clean ← collectAxioms b
    unless clean.isEmpty do throwError "clean computation has axioms: {b}"
    IO.println ((toJson (a.toString,b.toString,raw.toList.map Name.toString,clean.toList.map Name.toString)).compress)
