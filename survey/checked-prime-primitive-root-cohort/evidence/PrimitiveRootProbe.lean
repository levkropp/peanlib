import PrimitiveRootSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in [(`ZMod.isCyclic_units_prime,`Peanlib.PrimitiveRootSupport.cyclicPrime),(`reverse_lucas_primality,`Peanlib.PrimitiveRootSupport.lucasReverse),(`lucas_primality_iff,`Peanlib.PrimitiveRootSupport.lucasIff)] do
    let s ← getConstInfo source
    let t ← getConstInfo proof
    let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
    let .ok true := Kernel.isDefEq env {} s.type body | throwError "raw source type mismatch {source}"
    let mut rawDeps : Array Name := #[]
    for c in s.type.getUsedConstants do
      for ax in ← collectAxioms c do
        unless rawDeps.contains ax do rawDeps := rawDeps.push ax
    logInfo m!"actual full {source} type kernel-defeq, raw dependencies {rawDeps}"
