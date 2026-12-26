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
import ListSigmaLookup
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_8763f4f8bf8c : type_of% @List.lookupAll_eq_nil := by
  intro α β d a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaLookup.lookupNil certificate a l

theorem exact_7ff0fc6ce2b6 : type_of% @List.lookupAll_length_le_one := by
  intro α β d a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaLookup.lookupBound certificate a l h

theorem exact_a4b9b3896ef1 : type_of% @List.lookupAll_eq_dlookup := by
  intro α β d a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaLookup.lookupEqD certificate a l h

theorem exact_c77866fc4f84 : type_of% @List.lookupAll_nodup := by
  intro α β d a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaLookup.lookupNodup certificate a l h

theorem exact_bc26fdbf1df7 : type_of% @List.perm_lookupAll := by
  intro α β d a l1 l2 h hp
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaLookup.lookupPerm certificate a l1 l2 h hp
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_8763f4f8bf8c
#print axioms Peanlib.FinFunctionExact.exact_7ff0fc6ce2b6
#print axioms Peanlib.FinFunctionExact.exact_a4b9b3896ef1
#print axioms Peanlib.FinFunctionExact.exact_c77866fc4f84
#print axioms Peanlib.FinFunctionExact.exact_bc26fdbf1df7
