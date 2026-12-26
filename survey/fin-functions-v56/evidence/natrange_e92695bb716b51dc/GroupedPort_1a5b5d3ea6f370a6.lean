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
import ReplicateExact
import TakeBoundaryExact
import Mathlib.Data.List.TakeDrop
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4af985905398 : type_of% @List.take_eq_self_iff := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.takeSelf certificate l n

theorem exact_018f092e6d8c : type_of% @List.take_self_eq_iff := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.selfTake certificate l n

theorem exact_33c33adeb3a5 : type_of% @List.take_eq_left_iff := by
  intro α l r n
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.takeLeft certificate l r n

theorem exact_9a9826c4eb76 : type_of% @List.left_eq_take_iff := by
  intro α l r n
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.leftTake certificate l r n

theorem exact_356bb2bbca5d : type_of% @List.take_one_drop_eq_of_lt_length := by
  intro α l n h
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.takeOneDrop certificate l n h

theorem exact_f66f13b68365 : type_of% @List.cons_getElem_drop_succ := by
  intro α l n h
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.dropGet certificate l n h

theorem exact_6ff8c140d102 : type_of% @List.cons_get_drop_succ := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.dropGetFin certificate l n

theorem exact_7f9224c9394b : type_of% @List.take_concat_get' := by
  intro α l n h
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeBoundaryExact.takeConcat certificate l n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4af985905398
#print axioms Peanlib.FinFunctionExact.exact_018f092e6d8c
#print axioms Peanlib.FinFunctionExact.exact_33c33adeb3a5
#print axioms Peanlib.FinFunctionExact.exact_9a9826c4eb76
#print axioms Peanlib.FinFunctionExact.exact_356bb2bbca5d
#print axioms Peanlib.FinFunctionExact.exact_f66f13b68365
#print axioms Peanlib.FinFunctionExact.exact_6ff8c140d102
#print axioms Peanlib.FinFunctionExact.exact_7f9224c9394b
