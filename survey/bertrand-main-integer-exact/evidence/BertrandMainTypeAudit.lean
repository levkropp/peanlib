import BertrandMainBase
import Mathlib.Data.Nat.Choose.Factorization
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let a ← Elab.Term.elabType (← `(∀ {n:Nat}, 512≤n → n * (2*n)^Nat.sqrt (2*n) * 4^(2*n/3) ≤ 4^n))
  let b ← Elab.Term.elabType (← `(∀ {n:Nat}, 512≤n → n * Nat.pow (2*n) (Nat.sqrt (2*n)) * Nat.pow 4 (2*n/3) ≤ Nat.pow 4 n))
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  let .ok true := Kernel.isDefEq env {} a b | throwError "actual computational power type mismatch"
  let mut deps : Array String := #[]
  for c in a.getUsedConstants do
    for ax in ← collectAxioms c do unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println ((toJson deps).compress)
