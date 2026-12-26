import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import FinTypeCardExact
import Mathlib.Data.Fintype.Fin
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f8810d9036b8 : ∀ {n m:Nat}, (Peanlib.FinTypeCardExact.prefixList m n).length=Nat.min n m := by
  intro n m
  have certificate := Replay.exportedNegative
  exact Peanlib.FinTypeCardExact.filterCard certificate m n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f8810d9036b8
