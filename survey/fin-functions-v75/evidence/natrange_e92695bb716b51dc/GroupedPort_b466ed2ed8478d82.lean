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
import ShortlexExact
import Mathlib.Data.List.Shortlex
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_3272ef0856df : type_of% @List.shortlex_iff_lex := by
  intro α R l r e
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.iffLex certificate R l r e

theorem exact_1f32eaf260d3 : type_of% @List.shortlex_cons_iff := by
  intro α R inst a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.shortCons certificate R a l r

theorem exact_cd1625f40205 : type_of% @List.Shortlex.of_cons := by
  intro α R inst a l r h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ShortlexExact.shortCons certificate R a l r).mp h

theorem exact_c11d9ea3df1c : type_of% @List.Shortlex.cons := by
  intro α R inst a l r h
  have certificate := Replay.exportedNegative
  exact (Peanlib.ShortlexExact.shortCons certificate R a l r).mpr h

theorem exact_fd9f92b8ad05 : type_of% @List.not_shortlex_nil_right := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.notNil certificate R l

theorem exact_5408ba6bf933 : type_of% @List.shortlex_nil_or_eq_nil := by
  intro α R l
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.nilOr certificate R l

theorem exact_9dbf8e9a15d3 : type_of% @List.shortlex_singleton_iff := by
  intro α R a b
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.singleton certificate R a b

theorem exact_4e311c7fd6c9 : type_of% @List.Shortlex.append_right := by
  intro α R l r t h
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.appendRight certificate R l r t h

theorem exact_8b59024ee72f : type_of% @List.Shortlex.append_left := by
  intro α R l r h t
  have certificate := Replay.exportedNegative
  exact Peanlib.ShortlexExact.appendLeft certificate R l r t h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_3272ef0856df
#print axioms Peanlib.FinFunctionExact.exact_1f32eaf260d3
#print axioms Peanlib.FinFunctionExact.exact_cd1625f40205
#print axioms Peanlib.FinFunctionExact.exact_c11d9ea3df1c
#print axioms Peanlib.FinFunctionExact.exact_fd9f92b8ad05
#print axioms Peanlib.FinFunctionExact.exact_5408ba6bf933
#print axioms Peanlib.FinFunctionExact.exact_9dbf8e9a15d3
#print axioms Peanlib.FinFunctionExact.exact_4e311c7fd6c9
#print axioms Peanlib.FinFunctionExact.exact_8b59024ee72f
