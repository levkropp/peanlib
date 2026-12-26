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
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Zip
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_4df794dcd9b9 : type_of% @List.getElem_tails := by
  intro α l n h
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.getTails certificate l n h

theorem exact_ed2014ba1b6a : type_of% @List.get_tails := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.getTailsFin certificate l n

theorem exact_8e50a22d28b1 : type_of% @List.getElem_inits := by
  intro α l n h
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.getInits certificate l n h

theorem exact_fc1b26df1932 : type_of% @List.get_inits := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.getInitsFin certificate l n

theorem exact_9cbc9e03909a : type_of% @List.mem_inits := by
  intro α s t
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.memInits certificate s t

theorem exact_2b276908c555 : type_of% @List.mem_tails := by
  intro α s t
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.memTails certificate s t

theorem exact_00c27fb84d9c : type_of% @List.mem_zip_inits_tails := by
  intro α l s t
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.memZipSplit certificate l s t

theorem exact_d8c6987ade97 : type_of% @List.map_inits := by
  intro α l β f
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.mapInits certificate l f

theorem exact_0a6c50d79ade : type_of% @List.map_tails := by
  intro α l β f
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.mapTails certificate l f

theorem exact_9fe3bcaf6291 : type_of% @List.take_inits := by
  intro α l n
  have certificate := Replay.exportedNegative
  exact Peanlib.InitsTailsExact.takeInits certificate l n
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_4df794dcd9b9
#print axioms Peanlib.FinFunctionExact.exact_ed2014ba1b6a
#print axioms Peanlib.FinFunctionExact.exact_8e50a22d28b1
#print axioms Peanlib.FinFunctionExact.exact_fc1b26df1932
#print axioms Peanlib.FinFunctionExact.exact_9cbc9e03909a
#print axioms Peanlib.FinFunctionExact.exact_2b276908c555
#print axioms Peanlib.FinFunctionExact.exact_00c27fb84d9c
#print axioms Peanlib.FinFunctionExact.exact_d8c6987ade97
#print axioms Peanlib.FinFunctionExact.exact_0a6c50d79ade
#print axioms Peanlib.FinFunctionExact.exact_9fe3bcaf6291
