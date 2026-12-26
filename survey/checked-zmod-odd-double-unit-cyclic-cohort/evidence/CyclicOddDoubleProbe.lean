import CyclicOddDoubleSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let s ← getConstInfo `ZMod.isCyclic_units_two_mul_iff_of_odd
  let t ← getConstInfo `Peanlib.CyclicOddDoubleSupport.doubleCF
  let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} s.type body | throwError "raw source type mismatch"
  let mut rawDeps : Array Name := #[]
  for c in s.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  logInfo m!"actual full odd doubled cyclicity source type kernel-defeq, raw dependencies {rawDeps}"
