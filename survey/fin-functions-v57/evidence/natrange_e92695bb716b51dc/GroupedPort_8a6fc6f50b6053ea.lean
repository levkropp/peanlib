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
import ListLengthExact
import Mathlib.Data.List.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_07eb89e4a90f : type_of% @List.length_pos_iff_ne_nil := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenPos certificate l

theorem exact_4741a6f00fb9 : type_of% @List.exists_of_length_succ := by
  intro α n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.existsSucc certificate l n h

theorem exact_c426e721a2d5 : type_of% @List.length_eq_succ_iff := by
  intro α n l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenSucc certificate l n

theorem exact_dfd7b59e73e1 : type_of% @List.length_injective_iff := by
  intro α
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.injLength certificate

theorem exact_816c1fccb9f0 : type_of% @List.length_injective := by
  intro α inst
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.injLengthInst certificate

theorem exact_5668c7f8c07a : type_of% @List.length_eq_two := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenTwo certificate l

theorem exact_a7955554a033 : type_of% @List.length_eq_two' := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenTwoHead certificate l h

theorem exact_2d2cceff7b0c : type_of% @List.length_eq_three := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenThree certificate l

theorem exact_99668b21009e : type_of% @List.length_eq_four := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListLengthExact.lenFour certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_07eb89e4a90f
#print axioms Peanlib.FinFunctionExact.exact_4741a6f00fb9
#print axioms Peanlib.FinFunctionExact.exact_c426e721a2d5
#print axioms Peanlib.FinFunctionExact.exact_dfd7b59e73e1
#print axioms Peanlib.FinFunctionExact.exact_816c1fccb9f0
#print axioms Peanlib.FinFunctionExact.exact_5668c7f8c07a
#print axioms Peanlib.FinFunctionExact.exact_a7955554a033
#print axioms Peanlib.FinFunctionExact.exact_2d2cceff7b0c
#print axioms Peanlib.FinFunctionExact.exact_99668b21009e
