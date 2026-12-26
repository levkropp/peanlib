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
import ListFirstShape
import TakeWhileExact
import Mathlib.Data.List.TakeWhile
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4654faafe342 : type_of% @List.dropWhile_get_zero_not := by
  intro α p l hn
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeWhileExact.dropHead certificate p l hn

theorem exact_95433cc78f69 : type_of% @List.dropWhile_eq_nil_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeWhileExact.dropNil certificate p l

theorem exact_45c98a48222d : type_of% @List.dropWhile_eq_self_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeWhileExact.dropSelf certificate p l

theorem exact_77ae336b617f : type_of% @List.takeWhile_eq_self_iff := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeWhileExact.takeSelf certificate p l

theorem exact_64606f109b04 : type_of% @List.takeWhile_idem := by
  intro α p l
  have certificate := Replay.exportedNegative
  exact Peanlib.TakeWhileExact.takeIdem certificate p l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4654faafe342
#print axioms Peanlib.FinFunctionExact.exact_95433cc78f69
#print axioms Peanlib.FinFunctionExact.exact_45c98a48222d
#print axioms Peanlib.FinFunctionExact.exact_77ae336b617f
#print axioms Peanlib.FinFunctionExact.exact_64606f109b04
