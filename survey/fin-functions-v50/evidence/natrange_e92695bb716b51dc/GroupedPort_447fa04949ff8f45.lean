import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import NatRangeSubperm
import Mathlib.Data.Multiset.Range
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_447fa04949ff : ∀ {m n:Nat},(List.range m).Subperm (List.range n)↔m≤n := by
  intro m n
  have certificate := Replay.exportedNegative
  exact Peanlib.NatRangeSubperm.subperm certificate m n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_447fa04949ff
