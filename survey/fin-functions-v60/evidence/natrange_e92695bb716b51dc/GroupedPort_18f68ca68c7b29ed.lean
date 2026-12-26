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
import InitsTailsExact
import InitsTailsRelations
import Mathlib.Data.List.Infix
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_ff8561c90fc7 : type_of% @List.inits_append := by
  intro α s t
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.initsAppend certificate s t

theorem exact_9880b694749d : type_of% @List.tails_append := by
  intro α s t
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.tailsAppend certificate s t

theorem exact_1056e9cfe8cf : type_of% @List.inits_eq_tails := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.initsDual certificate l

theorem exact_4ad6d4d7bffb : type_of% @List.tails_eq_inits := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.tailsDual certificate l

theorem exact_0c7bec060c51 : type_of% @List.inits_reverse := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.initsReverse certificate l

theorem exact_367459d08782 : type_of% @List.tails_reverse := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.tailsReverse certificate l

theorem exact_7343b2d6e7d6 : type_of% @List.map_reverse_inits := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.reverseInitsMap certificate l

theorem exact_33924186176d : type_of% @List.map_reverse_tails := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsRelations.reverseTailsMap certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_ff8561c90fc7
#print axioms Peanlib.FinFunctionExact.exact_9880b694749d
#print axioms Peanlib.FinFunctionExact.exact_1056e9cfe8cf
#print axioms Peanlib.FinFunctionExact.exact_4ad6d4d7bffb
#print axioms Peanlib.FinFunctionExact.exact_0c7bec060c51
#print axioms Peanlib.FinFunctionExact.exact_367459d08782
#print axioms Peanlib.FinFunctionExact.exact_7343b2d6e7d6
#print axioms Peanlib.FinFunctionExact.exact_33924186176d
