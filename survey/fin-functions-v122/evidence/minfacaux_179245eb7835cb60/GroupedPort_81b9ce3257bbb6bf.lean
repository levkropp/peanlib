import Replay
import FinTableBase
import FinTableSupport
import NatMinFacAuxExact
import Mathlib.Data.Nat.Prime.Defs
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_81b9ce3257bb : ∀ {n:Nat}, 2≤n → ∀ (k i:Nat), k=2*i+3 → (∀ (m:Nat),2≤m → m ∣ n → k≤m) → Peanlib.NatMinFacAuxExact.minFacPropCF n (Peanlib.LucasMinFac.cleanMinFacAux n k) := by
  intro n hn k i e a
  have certificate := Replay.exportedNegative
  exact Peanlib.NatMinFacAuxExact.auxHasProp certificate hn k i e a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_81b9ce3257bb
