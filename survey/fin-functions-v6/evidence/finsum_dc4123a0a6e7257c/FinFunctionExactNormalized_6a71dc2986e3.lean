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
theorem exact_6a71dc2986e3 : ∀ {i n m:Nat} (hi:i<n) (hm:i+1<m) (t:Fin n→Nat), Peanlib.FinSumClean.tailSum t i=t ⟨i,hi⟩+Peanlib.FinSumClean.tailSum t (i+1) := by
  intro i n m hi hm t
  have certificate := Replay.exportedNegative
  exact Peanlib.FinSumClean.tailRec certificate t i hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6a71dc2986e3
