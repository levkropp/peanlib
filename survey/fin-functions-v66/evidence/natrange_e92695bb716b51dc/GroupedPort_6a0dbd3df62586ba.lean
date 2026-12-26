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
import LastBoundaryExact
import InitsTailsExact
import InitsTailsRelations
import PrefixExact
import SublistsLenExact
import SublistsMembershipExact
import SublistsRelationsExact
import SublistsComplementExact
import SublistsReverseExact
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_525e1f857e33 : type_of% @List.revzip_sublists := by
  intro α l l₁ l₂ h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsComplementExact.complementAll certificate l l₁ l₂ h

theorem exact_64fd0c2fe06e : type_of% @List.revzip_sublists' := by
  intro α l l₁ l₂ h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsComplementExact.complementPrime certificate l l₁ l₂ h

theorem exact_0f6de755db1b : type_of% @List.sublists_reverse := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsReverseExact.reverseAll certificate l

theorem exact_67275836c33c : type_of% @List.sublists_eq_sublists' := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsReverseExact.allEqPrime certificate l

theorem exact_2cbb69595158 : type_of% @List.sublists'_reverse := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsReverseExact.reversePrime certificate l

theorem exact_0dfc80b4feb1 : type_of% @List.sublists'_eq_sublists := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsReverseExact.primeEqAll certificate l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_525e1f857e33
#print axioms Peanlib.FinFunctionExact.exact_64fd0c2fe06e
#print axioms Peanlib.FinFunctionExact.exact_0f6de755db1b
#print axioms Peanlib.FinFunctionExact.exact_67275836c33c
#print axioms Peanlib.FinFunctionExact.exact_2cbb69595158
#print axioms Peanlib.FinFunctionExact.exact_0dfc80b4feb1
