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
import PaddedTakeExact
import Mathlib.Data.List.TakeDrop
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_29f513c800f7 : type_of% @List.takeI_length := by
  intro α inst n l
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeILen certificate n l

theorem exact_6db36dfc649f : type_of% @List.takeI_nil := by
  intro α inst n
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeINil certificate n

theorem exact_9ac102d732e8 : type_of% @List.takeI_eq_take := by
  intro α inst n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeIEq certificate n l h

theorem exact_f8138217e82c : type_of% @List.takeI_left := by
  intro α inst l r
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeILeft certificate l r

theorem exact_c60de43c47dc : type_of% @List.takeI_left' := by
  intro α inst l r n h
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeILeftEq certificate l r n h

theorem exact_a2299c34fd51 : type_of% @List.takeD_length := by
  intro α n l a
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeDLen certificate n l a

theorem exact_26c4d9b7feb2 : type_of% @List.takeD_eq_take := by
  intro α n l a h
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeDEq certificate n l a h

theorem exact_8932c65bb8e6 : type_of% @List.takeD_left := by
  intro α l r a
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeDLeft certificate l r a

theorem exact_a39832e28417 : type_of% @List.takeD_left' := by
  intro α l r n a h
  have certificate := Replay.exportedNegative
  exact Peanlib.PaddedTakeExact.takeDLeftEq certificate l r n a h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_29f513c800f7
#print axioms Peanlib.FinFunctionExact.exact_6db36dfc649f
#print axioms Peanlib.FinFunctionExact.exact_9ac102d732e8
#print axioms Peanlib.FinFunctionExact.exact_f8138217e82c
#print axioms Peanlib.FinFunctionExact.exact_c60de43c47dc
#print axioms Peanlib.FinFunctionExact.exact_a2299c34fd51
#print axioms Peanlib.FinFunctionExact.exact_26c4d9b7feb2
#print axioms Peanlib.FinFunctionExact.exact_8932c65bb8e6
#print axioms Peanlib.FinFunctionExact.exact_a39832e28417
