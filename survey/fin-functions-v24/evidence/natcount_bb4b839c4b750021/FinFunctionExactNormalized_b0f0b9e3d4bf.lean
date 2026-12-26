import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListSliceShape
import ListSplitCount
import Mathlib.Data.List.SplitLengths
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_b0f0b9e3d4bf : ∀ {α:Type u} (l:List α) (sz:List Nat), Peanlib.ListSplitCount.sumCF sz≤l.length→(sz.splitLengths l).map List.length=sz := by
  intro α l sz h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSplitCount.mapExact certificate l sz h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_b0f0b9e3d4bf
