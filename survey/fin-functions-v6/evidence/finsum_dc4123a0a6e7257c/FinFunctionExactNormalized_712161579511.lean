import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_712161579511 : ∀ {i n m:Nat} (hi:i<n) (hm:m=i+1) (t:Fin n→Nat), (∀ j:Fin n,m≤j.val→t j=0)→Peanlib.FinSumClean.tailSum t i=t ⟨i,hi⟩ := by
  intro i n m hi hm t ht
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSumClean.tailLast certificate t i hi hm ht
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_712161579511
