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
theorem exact_c8e1ea1d74bf : ∀ {α:Type u} (ts is:List α), (Peanlib.ListPermRecClean.permAuxCF ts is).length+Nat.factorial is.length=Nat.factorial (ts.length+is.length) := by
  intro α ts is
  have certificate := Replay.exportedNegative
  exact Peanlib.ListPermutationFactorial.auxFactorial certificate ts is
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c8e1ea1d74bf
