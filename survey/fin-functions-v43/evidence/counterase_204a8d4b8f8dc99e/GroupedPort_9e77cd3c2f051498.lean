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
import ListSigmaKeyNodup
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_5244b91d75b5 : type_of% @List.NodupKeys.kerase := by
  intro α β l d a h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.eraseKeyNodup certificate a l h

theorem exact_06cb9fc78622 : type_of% @List.notMem_keys_kerase := by
  intro α β d a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.eraseKeyAbsent certificate a l h

theorem exact_158bc08c5b09 : type_of% @List.dlookup_kerase := by
  intro α β d a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.dlookupErase certificate a l h

theorem exact_e09a3bc98091 : type_of% @List.kinsert_nodupKeys := by
  intro α β d a b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.keyInsertNodup certificate a b l h

theorem exact_2ca2fab7aa6d : type_of% @List.nodupKeys_dedupKeys := by
  intro α β d l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.dedupKeyNodup certificate l

theorem exact_a13824a8a066 : type_of% @List.NodupKeys.kunion := by
  intro α β l1 l2 d h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaKeyNodup.unionKeyNodup certificate l1 l2 h1 h2
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_5244b91d75b5
#print axioms Peanlib.FinFunctionExact.exact_06cb9fc78622
#print axioms Peanlib.FinFunctionExact.exact_158bc08c5b09
#print axioms Peanlib.FinFunctionExact.exact_e09a3bc98091
#print axioms Peanlib.FinFunctionExact.exact_2ca2fab7aa6d
#print axioms Peanlib.FinFunctionExact.exact_a13824a8a066
