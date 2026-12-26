import LucasSupport
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let s ← getConstInfo `lucas_primality
  let t ← getConstInfo `Peanlib.LucasSupport.lucasCF
  let .forallE _ _ body _ := t.type | throwError "certificate binder absent"
  let .ok true := Kernel.isDefEq env {} s.type body | throwError "Lucas raw type mismatch"
  let mut rawDeps : Array Name := #[]
  for c in s.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  logInfo m!"actual Lucas full type kernel-defeq, raw dependencies {rawDeps}"
