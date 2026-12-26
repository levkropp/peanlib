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
import BoolListQuantifiersExact
import Mathlib.Data.Bool.AllAny
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1dc42c967500 : type_of% @List.all_iff_forall_prop := by
  intro α p inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolListQuantifiersExact.allProp certificate p l

theorem exact_18967cb1f1d5 : type_of% @List.any_iff_exists_prop := by
  intro α p inst l
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolListQuantifiersExact.anyProp certificate p l

theorem exact_7c17b162dd0a : type_of% @List.any_of_mem := by
  intro α l a p ha h
  have certificate := Replay.exportedNegative
  exact Peanlib.BoolListQuantifiersExact.anyMem certificate p l a ha h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1dc42c967500
#print axioms Peanlib.FinFunctionExact.exact_18967cb1f1d5
#print axioms Peanlib.FinFunctionExact.exact_7c17b162dd0a
