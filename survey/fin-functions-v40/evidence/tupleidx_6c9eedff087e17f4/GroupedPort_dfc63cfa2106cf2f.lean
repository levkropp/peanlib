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
import FinTupleIndex
import ListNodupCount
import ListOffDiagIndex
import ListOffDiagNodup
import Mathlib.Data.List.OffDiag
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8b855a8756e4 : type_of% @List.Nodup.offDiag := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagNodup.offDiagNodup certificate l h

theorem exact_e8fefae12645 : type_of% @List.Nodup.of_offDiag := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagNodup.ofOffDiagNodup certificate l h

theorem exact_715052263308 : type_of% @List.nodup_offDiag := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListOffDiagNodup.offDiagNodupIff certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8b855a8756e4
#print axioms Peanlib.FinFunctionExact.exact_e8fefae12645
#print axioms Peanlib.FinFunctionExact.exact_715052263308
