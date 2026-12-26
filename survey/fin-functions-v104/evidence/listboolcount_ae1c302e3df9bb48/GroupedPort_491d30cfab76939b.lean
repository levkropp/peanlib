import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import MultisetCountClean
import MultisetSmallCountExact
import Mathlib.Data.Multiset.Count
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_2794131494fd : ∀ {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α), Peanlib.MultisetCountClean.countCF p (Peanlib.MultisetSmallCountExact.fromList l)=l.countP (fun a=>decide (p a)) := by
  intro α p inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.coeCountP certificate p l

theorem exact_cc54246b4f4b : ∀ {α:Type u} (p:α→Prop) [DecidablePred p], Peanlib.MultisetCountClean.countCF p (Peanlib.MultisetSmallCountExact.fromList [])=0 := by
  intro α p inst
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.countPZero certificate p

theorem exact_148d3ab7f496 : ∀ {α:Type u} [DecidableEq α] (a:α) (l:List α), Peanlib.MultisetCountClean.countCF (a=·) (Peanlib.MultisetSmallCountExact.fromList l)=Peanlib.MultisetSmallCountExact.listCountCF a l := by
  intro α inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.coeCount certificate a l

theorem exact_910b22854157 : ∀ {α:Type u} [DecidableEq α] (a:α), Peanlib.MultisetCountClean.countCF (a=·) (Peanlib.MultisetSmallCountExact.fromList [])=0 := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.countZeroQ certificate a

theorem exact_fe2b1ca5afcb : ∀ {α:Type u} [DecidableEq α] (a:α), Peanlib.MultisetCountClean.countCF (a=·) (Peanlib.MultisetSmallCountExact.fromList [a])=1 := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.countSingleSelf certificate a

theorem exact_25ff1139bd92 : ∀ {α:Type u} [DecidableEq α] (a b:α), Peanlib.MultisetCountClean.countCF (a=·) (Peanlib.MultisetSmallCountExact.fromList [b])=(if a=b then 1 else 0) := by
  intro α inst a b
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCountExact.countSingle certificate a b
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_2794131494fd
#print axioms Peanlib.FinFunctionExact.exact_cc54246b4f4b
#print axioms Peanlib.FinFunctionExact.exact_148d3ab7f496
#print axioms Peanlib.FinFunctionExact.exact_910b22854157
#print axioms Peanlib.FinFunctionExact.exact_fe2b1ca5afcb
#print axioms Peanlib.FinFunctionExact.exact_25ff1139bd92
