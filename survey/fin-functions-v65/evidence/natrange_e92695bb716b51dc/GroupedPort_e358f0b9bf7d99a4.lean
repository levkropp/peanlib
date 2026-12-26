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
import Mathlib.Data.List.Sublists
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_231fa20cd6d5 : type_of% @List.sublists'_cons := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsMembershipExact.primeCons certificate a l

theorem exact_80a62a432c5b : type_of% @List.mem_sublists' := by
  intro α s l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsMembershipExact.memPrime certificate l s

theorem exact_bf3c272fa459 : type_of% @List.mem_sublists := by
  intro α s l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsMembershipExact.memAll certificate l s

theorem exact_6b6f1a2c95b6 : type_of% @List.sublistsLen_sublist_sublists' := by
  intro α n l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsMembershipExact.lenSubPrime certificate n l

theorem exact_11c6e737fb29 : type_of% @List.sublists_perm_sublists' := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.sublistsPerm certificate l

theorem exact_7f113f6f26d3 : type_of% @List.nodup_sublists := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.allNodup certificate l

theorem exact_879dc12a0b1c : type_of% @List.nodup_sublists' := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.primeNodup certificate l

theorem exact_f584be3a0ad7 : type_of% @List.Nodup.of_sublists := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SublistsRelationsExact.allNodup certificate l).mp h

theorem exact_026585f62c34 : type_of% @List.Nodup.sublists := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SublistsRelationsExact.allNodup certificate l).mpr h

theorem exact_3943949b7ccc : type_of% @List.Nodup.of_sublists' := by
  intro α l h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SublistsRelationsExact.primeNodup certificate l).mp h

theorem exact_83850f977de8 : type_of% @List.nodup_sublistsLen := by
  intro α n l h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.lenNodup certificate n l h

theorem exact_ee6f65019b01 : type_of% @List.Sublist.sublists' := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.primeSublist certificate l r h

theorem exact_eebad8dd0d11 : type_of% @List.sublists'_sublist_sublists'_iff := by
  intro α l r
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.primeSublistIff certificate l r

theorem exact_4daff3d1d2ce : type_of% @List.subperm_of_sublists'_subperm_sublists' := by
  intro α l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.subpermOfPrime certificate l r h

theorem exact_a3bc9a712b53 : type_of% @List.sublists_cons_perm_append := by
  intro α a l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.consPerm certificate a l

theorem exact_9581393cfc89 : type_of% @List.sublists'_map := by
  intro α β f l
  have certificate := Replay.exportedNegative
  exact Peanlib.SublistsRelationsExact.primeMap certificate f l
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_231fa20cd6d5
#print axioms Peanlib.FinFunctionExact.exact_80a62a432c5b
#print axioms Peanlib.FinFunctionExact.exact_bf3c272fa459
#print axioms Peanlib.FinFunctionExact.exact_6b6f1a2c95b6
#print axioms Peanlib.FinFunctionExact.exact_11c6e737fb29
#print axioms Peanlib.FinFunctionExact.exact_7f113f6f26d3
#print axioms Peanlib.FinFunctionExact.exact_879dc12a0b1c
#print axioms Peanlib.FinFunctionExact.exact_f584be3a0ad7
#print axioms Peanlib.FinFunctionExact.exact_026585f62c34
#print axioms Peanlib.FinFunctionExact.exact_3943949b7ccc
#print axioms Peanlib.FinFunctionExact.exact_83850f977de8
#print axioms Peanlib.FinFunctionExact.exact_ee6f65019b01
#print axioms Peanlib.FinFunctionExact.exact_eebad8dd0d11
#print axioms Peanlib.FinFunctionExact.exact_4daff3d1d2ce
#print axioms Peanlib.FinFunctionExact.exact_a3bc9a712b53
#print axioms Peanlib.FinFunctionExact.exact_9581393cfc89
