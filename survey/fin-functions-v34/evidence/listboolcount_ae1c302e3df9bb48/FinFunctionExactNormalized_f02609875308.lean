import Replay
import FinTableSupport
import FinPredicateSupport
import FinCountClean
import NatCountPA
import NatCountExtra
import ListBoolCount
import ListNodupCount
import ListDedupCount
import Mathlib.Data.List.Dedup
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_f02609875308 : ∀ {α:Type u} [d:DecidableEq α] (l:List α) (a:α), l.dedup.count a=@ite Nat (a∈l) (Peanlib.ListDedupCount.decMemCF a l) 1 0 := by
  intro α d l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDedupCount.countDedup certificate l a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_f02609875308
