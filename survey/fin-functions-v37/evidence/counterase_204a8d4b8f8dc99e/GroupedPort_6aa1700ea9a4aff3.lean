import Replay
import FinTableBase
import FinTableSupport
import FinFindClean
import FinPredicateSupport
import FinCountClean
import FinSumClean
import NatCountPA
import FinDecision
import NatCountExtra
import ListBoolCount
import ListEraseIndex
import ListNodupCount
import ListDedupCount
import ListCountErase
import ListSubpermCount
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Perm.Basic
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_a8c58b99e9e4 : type_of% @List.subperm_iff_count := by
  intro α l1 l2 d
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSubpermCount.subpermIff certificate l1 l2

theorem exact_a29e4e5076c6 : type_of% @List.perm_replicate_append_replicate := by
  intro α d l a b m n h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSubpermCount.permReplicatePair certificate l a b m n h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_a8c58b99e9e4
#print axioms Peanlib.FinFunctionExact.exact_a29e4e5076c6
