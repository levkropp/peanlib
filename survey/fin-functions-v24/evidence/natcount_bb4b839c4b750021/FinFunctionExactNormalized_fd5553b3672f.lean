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
theorem exact_fd5553b3672f : ∀ {α:Type u} (l:List α) (sz:List Nat) (h:Peanlib.ListSplitCount.sumCF sz≤l.length) (i:Nat) (hi:i<(sz.splitLengths l).length), ((sz.splitLengths l)[i]).length=sz[i]'( Peanlib.ListSplitCount.chunkIndex l sz i hi) := by
  intro α l sz h i hi
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSplitCount.getAllExact certificate l sz h i hi
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_fd5553b3672f
