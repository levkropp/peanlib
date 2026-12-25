import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListEraseIndex
import ListUnitShape
import ListProductShape
import ListPermutationLength
import ListPermutationFactorial
import Mathlib.Data.List.Permutation
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7e810ca41089 : ∀ {α:Type u} (l:List α), (Peanlib.ListPermRecClean.permCF l).length=Nat.factorial l.length := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermutationFactorial.permFactorial certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7e810ca41089
