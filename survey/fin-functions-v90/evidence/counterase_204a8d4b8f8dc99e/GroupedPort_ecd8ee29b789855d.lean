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
import AListExact
import AListUnionExact
import LookmapClean
import AListPermExact
import ListSigmaAnyExact
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_6cf6b24c1d1a : type_of% @List.dlookup_isSome := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.dlookupSome certificate a l

theorem exact_8af3b824c60c : type_of% @List.dlookup_eq_none := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.dlookupNone certificate a l

theorem exact_af5636704130 : type_of% @List.of_mem_dlookup := by
  intro α β inst a v l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.ofLookupMem certificate a v l h

theorem exact_4ba26a7a0a14 : type_of% @List.mem_dlookup := by
  intro α β inst a v l nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.lookupOfMem certificate a v l nd h

theorem exact_5bad2328de44 : type_of% @List.mem_dlookup_iff := by
  intro α β inst a v l nd
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.dlookupMem certificate a v l nd

theorem exact_a93400216c95 : type_of% @List.perm_dlookup := by
  intro α β inst a l r nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.permLookup certificate a l r nd h

theorem exact_f1400114f6cd : type_of% @List.lookup_ext := by
  intro α β inst l r nd ndR h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.lookupExt certificate l r nd ndR h

theorem exact_91093cb64be9 : type_of% @List.sublist_dlookup := by
  intro α β inst l r a v nd h hm
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.sublistLookup certificate a v l r nd h hm

theorem exact_14c977011a35 : type_of% @List.kerase_of_notMem_keys := by
  intro α β inst a l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.eraseAbsent certificate a l h

theorem exact_89f91c14e8c1 : type_of% @List.kerase_keys_subset := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact fun {x} hx=>Peanlib.ListSigmaAnyExact.eraseKeySubsetAny certificate a l hx

theorem exact_db019d44bdce : type_of% @List.mem_keys_of_mem_keys_kerase := by
  intro α β inst a b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.eraseKeySubsetAny certificate b l h

theorem exact_1fa3b6df3198 : type_of% @List.mem_keys_kerase_of_ne := by
  intro α β inst a b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.eraseMemOther certificate a b l h

theorem exact_6b0ccc2cf6c6 : type_of% @List.dlookup_kerase_ne := by
  intro α β inst a b l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.eraseLookupAny certificate a b l h

theorem exact_5c97c6870c60 : type_of% @List.mem_keys_kinsert := by
  intro α β inst a b v l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.insertMemAny certificate a b v l

theorem exact_c162b18ae7fb : type_of% @List.dlookup_kinsert_ne := by
  intro α β inst a b v l h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.insertLookupAny certificate a b v l h

theorem exact_1e0fc99af981 : type_of% @List.dlookup_dedupKeys := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.dedupLookup certificate a l

theorem exact_201a3fa9488c : type_of% @List.mem_keys_kunion := by
  intro α β inst a l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionMemAny certificate a l r

theorem exact_82f50d751be1 : type_of% @List.dlookup_kunion_left := by
  intro α β inst a l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionLeftAny certificate a l r h

theorem exact_2d01d12ccc23 : type_of% @List.dlookup_kunion_right := by
  intro α β inst a l r h
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionRightAny certificate a l r h

theorem exact_cbc695e0c042 : type_of% @List.mem_dlookup_kunion := by
  intro α β inst a v l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionLookupAny certificate a v l r

theorem exact_1af847b588c8 : type_of% @List.dlookup_kunion_eq_some := by
  intro α β inst a v l r
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionLookupAny certificate a v l r

theorem exact_3ada6a947da0 : type_of% @List.mem_dlookup_kunion_middle := by
  intro α β inst a v l m r h hn
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaAnyExact.unionMiddleAny certificate a v l m r h hn
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_6cf6b24c1d1a
#print axioms Peanlib.FinFunctionExact.exact_8af3b824c60c
#print axioms Peanlib.FinFunctionExact.exact_af5636704130
#print axioms Peanlib.FinFunctionExact.exact_4ba26a7a0a14
#print axioms Peanlib.FinFunctionExact.exact_5bad2328de44
#print axioms Peanlib.FinFunctionExact.exact_a93400216c95
#print axioms Peanlib.FinFunctionExact.exact_f1400114f6cd
#print axioms Peanlib.FinFunctionExact.exact_91093cb64be9
#print axioms Peanlib.FinFunctionExact.exact_14c977011a35
#print axioms Peanlib.FinFunctionExact.exact_89f91c14e8c1
#print axioms Peanlib.FinFunctionExact.exact_db019d44bdce
#print axioms Peanlib.FinFunctionExact.exact_1fa3b6df3198
#print axioms Peanlib.FinFunctionExact.exact_6b0ccc2cf6c6
#print axioms Peanlib.FinFunctionExact.exact_5c97c6870c60
#print axioms Peanlib.FinFunctionExact.exact_c162b18ae7fb
#print axioms Peanlib.FinFunctionExact.exact_1e0fc99af981
#print axioms Peanlib.FinFunctionExact.exact_201a3fa9488c
#print axioms Peanlib.FinFunctionExact.exact_82f50d751be1
#print axioms Peanlib.FinFunctionExact.exact_2d01d12ccc23
#print axioms Peanlib.FinFunctionExact.exact_cbc695e0c042
#print axioms Peanlib.FinFunctionExact.exact_1af847b588c8
#print axioms Peanlib.FinFunctionExact.exact_3ada6a947da0
