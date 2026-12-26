import PrimePowerCyclicSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let s ← getConstInfo `ZMod.isCyclic_units_of_prime_pow
  let t ← getConstInfo `Peanlib.PrimePowerCyclicSupport.oddPowCyclic
  let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} s.type body | throwError "raw source type mismatch"
  let mut rawDeps : Array Name := #[]
  for c in s.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  logInfo m!"actual full odd-prime-power cyclicity source type kernel-defeq, raw dependencies {rawDeps}"
