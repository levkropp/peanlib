import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListNodupCount
import Mathlib.Data.List.Nodup
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_9539ab0a390a : ∀ {α:Type u} {l:List α} [d:BEq α] [law:LawfulBEq α], Function.Bijective l.get ↔ ∀ a,l.count a=1 := by
  intro α l d law
  have certificate := Replay.exportedNegative
  exact Peanlib.ListNodupCount.getBijective certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_9539ab0a390a
