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
theorem exact_7ec8a061fa58 : ∀ {α:Type u} (l:List α) (sz:List Nat), l.length≤Peanlib.ListSplitCount.sumCF sz→(sz.splitLengths l).flatten=l := by
  intro α l sz h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSplitCount.flattenExact certificate l sz h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7ec8a061fa58
