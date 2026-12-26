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
import RevzipExact
import TakeBoundaryExact
import ListLengthExact
import InitsTailsExact
import PrefixExact
import Mathlib.Data.List.Infix
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_44ec07930e16 : type_of% @List.IsPrefix.take := by
  intro α l r h n
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.prefixTakeRel certificate l r h n

theorem exact_d5f33a67efad : type_of% @List.IsPrefix.drop := by
  intro α l r h n
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.prefixDropRel certificate l r h n

theorem exact_b670e510516f : type_of% @List.isPrefix_append_of_length := by
  intro α l r s h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.prefixAppendIff certificate l r s h

theorem exact_f57c3b714aca : type_of% @List.take_isPrefix_take := by
  intro α l m n
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.takePrefixIff certificate l m n

theorem exact_4a879347655d : type_of% @List.concat_get_prefix := by
  intro α l r h hl
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.concatPrefix certificate l r h hl

theorem exact_0b212c2703d8 : type_of% @List.prefix_append_drop := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.prefixDropAppend certificate l r h

theorem exact_c3d194d9f379 : type_of% @List.singleton_infix_iff := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.singletonInfix certificate a l

theorem exact_58719143040f : type_of% @List.singleton_infix_singleton_iff := by
  intro α a b
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.singletonInfixSingleton certificate a b

theorem exact_c88ad9d9f6b8 : type_of% @List.infix_singleton_iff := by
  intro α l a
  have certificate := Replay.exportedNegative
  exact Peanlib.PrefixExact.infixSingleton certificate l a
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_44ec07930e16
#print axioms Peanlib.FinFunctionExact.exact_d5f33a67efad
#print axioms Peanlib.FinFunctionExact.exact_b670e510516f
#print axioms Peanlib.FinFunctionExact.exact_f57c3b714aca
#print axioms Peanlib.FinFunctionExact.exact_4a879347655d
#print axioms Peanlib.FinFunctionExact.exact_0b212c2703d8
#print axioms Peanlib.FinFunctionExact.exact_c3d194d9f379
#print axioms Peanlib.FinFunctionExact.exact_58719143040f
#print axioms Peanlib.FinFunctionExact.exact_c88ad9d9f6b8
