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
theorem exact_f13343466b9f : ∀ {α:Type u} (l:List α) (sz:List Nat) {i:Nat} (hi:i<sz.length), Peanlib.ListSplitCount.sumCF (sz.take (i+1))≤l.length→((sz.splitLengths l)[i]'(Peanlib.ListSplitCount.indexChunk l sz i hi)).length=sz[i] := by
  intro α l sz i hi h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSplitCount.getPrefixExact certificate l sz i hi h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f13343466b9f
