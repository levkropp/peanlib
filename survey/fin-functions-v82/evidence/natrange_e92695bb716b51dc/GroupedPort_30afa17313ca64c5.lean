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
import ListDropRightExact
import TakeBoundaryExact
import Mathlib.Data.List.DropRight
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8b5dc3589eaf : type_of% @List.rdrop_zero := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropZero certificate l

theorem exact_144af3257553 : type_of% @List.rtake_zero := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rtakeZero certificate l

theorem exact_ff7db82ed0bb : type_of% @List.rdrop_append_length := by
  intro α l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppend certificate l r

theorem exact_0af51b425eaa : type_of% @List.rdrop_append_of_le_length := by
  intro α l r k hk
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppendLe certificate l r k hk

theorem exact_e6233e61fb2b : type_of% @List.rdrop_add := by
  intro α l i j
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAdd certificate l i j

theorem exact_a2408dd828c6 : type_of% @List.rdrop_append_length_add := by
  intro α l r k
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropAppendAdd certificate l r k

theorem exact_26a9f266cf87 : type_of% @List.rdrop_concat_succ := by
  intro α l n x
  have certificate := Replay.exportedNegative
  exact Peanlib.ListDropRightExact.rdropConcat certificate l n x
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8b5dc3589eaf
#print axioms Peanlib.FinFunctionExact.exact_144af3257553
#print axioms Peanlib.FinFunctionExact.exact_ff7db82ed0bb
#print axioms Peanlib.FinFunctionExact.exact_0af51b425eaa
#print axioms Peanlib.FinFunctionExact.exact_e6233e61fb2b
#print axioms Peanlib.FinFunctionExact.exact_a2408dd828c6
#print axioms Peanlib.FinFunctionExact.exact_26a9f266cf87
