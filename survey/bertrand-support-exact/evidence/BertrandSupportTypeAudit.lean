import BertrandSupportBase
import Mathlib.Data.Nat.Choose.Factorization
import Lean.Util.CollectAxioms
open Lean Elab Command
open scoped BigOperators
run_cmd liftTermElabM do
  let env ← getEnv
  let a ← Elab.Term.elabType (← `(∀ n:Nat, 2<n → (∀ p:Nat, Nat.Prime p → n<p → 2*n<p) → Nat.centralBinom n = ∏ p ∈ Finset.range (2*n/3+1), p^(Nat.centralBinom n).factorization p))
  let b ← Elab.Term.elabType (← `(∀ n:Nat, 2<n → (∀ p:Nat, Peanlib.LegendreExact.cleanPrime p → n<p → 2*n<p) → Peanlib.KummerExact.chooseNat (2*n) n = Peanlib.FactorizationRangeGraphExact.fullRangeProd (Peanlib.KummerExact.chooseNat (2*n) n) (2*n/3+1)))
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  let .ok true := Kernel.isDefEq env {} a b | throwError "computational range-product source type mismatch"
  let mut deps : Array String := #[]
  for c in a.getUsedConstants do
    for ax in ← collectAxioms c do unless deps.contains ax.toString do deps := deps.push ax.toString
  IO.println ((toJson deps).compress)
