import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import ListUnitShape
import NatRangeExact
import DestutterExact
import DestutterMapExact
import Mathlib.Data.List.Destutter
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_12a317868e82 : type_of% @List.map_destutter := by
  intro α β R inst S instS f l h
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterMapExact.mapAll certificate R S f l h

theorem exact_e7f6d769f451 : type_of% @List.map_destutter_ne := by
  intro α β l f hf inst instB
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterMapExact.mapNe certificate f l hf

theorem exact_c76a7cfc86ff : type_of% @List.Pairwise.destutter_eq_dedup := by
  intro α inst R ha l h
  have certificate := Replay.exportedNegative
  exact Peanlib.DestutterMapExact.pairwiseDedup certificate R l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_12a317868e82
#print axioms Peanlib.FinFunctionExact.exact_e7f6d769f451
#print axioms Peanlib.FinFunctionExact.exact_c76a7cfc86ff
