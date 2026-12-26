import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListEraseIndex
import ListNodupCount
import ListDedupCount
import ListCountErase
import Mathlib.Data.List.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_46d409f27c66 : ∀ {α:Type u} [d:BEq α] [law:LawfulBEq α] (p:α→Bool) (l:List α) (a:α), (l.erase a).countP p=l.countP p-@ite Nat (a∈l ∧ p a=true) (Peanlib.ListCountErase.eraseDecision p l a) 1 0 := by
  intro α d law p l a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListCountErase.eraseCount certificate p l a

theorem exact_26fcf319724e : type_of% @List.count_diff := by
  intro α d law a l1 l2
  have certificate := Replay.exportedNegative
  exact Peanlib.ListCountErase.countDiff certificate a l1 l2

theorem exact_ba97ab962fe5 : type_of% @List.countP_diff := by
  intro α d law l1 l2 h p
  have certificate := Replay.exportedNegative
  exact Peanlib.ListCountErase.countPDiff certificate p l1 l2 h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_46d409f27c66
#print axioms Peanlib.FinFunctionExact.exact_26fcf319724e
#print axioms Peanlib.FinFunctionExact.exact_ba97ab962fe5
