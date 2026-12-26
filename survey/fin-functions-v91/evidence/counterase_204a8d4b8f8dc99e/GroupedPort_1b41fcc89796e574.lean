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
import ListSigmaMapExact
import AListRecordExact
import Mathlib.Data.List.Sigma
import Mathlib.Data.List.AList
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_428f37a8710f : type_of% @List.map_dlookup_eq_find := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.mapFind certificate a l

theorem exact_27473e9df37d : type_of% @List.dlookup_map := by
  intro α γ β δ inst instG l f hf g a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.dlookupMap certificate f g hf a l

theorem exact_f1d8e2e499d3 : type_of% @List.dlookup_map₁ := by
  intro α γ inst instG β l f hf a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.dlookupMap1 certificate f hf a l

theorem exact_dac70ff5f91d : type_of% @List.dlookup_map₂ := by
  intro α inst β δ l g a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.dlookupMap2 certificate g a l

theorem exact_0d897c696818 : type_of% @List.dlookup_append := by
  intro α β inst l r a
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.appendLookup certificate l r a

theorem exact_5ebb5d96108f : type_of% @List.kextract_eq_dlookup_kerase := by
  intro α β inst a l
  have certificate := Replay.exportedNegative
  exact Peanlib.ListSigmaMapExact.extractEq certificate a l

theorem exact_140d96e626fa : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] (a b:α) (s:AList β), Peanlib.AListRecordExact.eraseCF Replay.exportedNegative b (Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a s)=Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a (Peanlib.AListRecordExact.eraseCF Replay.exportedNegative b s) := by
  intro α β inst a b s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.eraseErase certificate a b s

theorem exact_5ea0b1148b55 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v w:β a} (s:AList β), Peanlib.AListUnionExact.insertCF Replay.exportedNegative a w (Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v s)=Peanlib.AListUnionExact.insertCF Replay.exportedNegative a w s := by
  intro α β inst a v w s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.insertInsert certificate a v w s

theorem exact_24cbc202a031 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a b:α} {v:β a} {w:β b} (s:AList β), a≠b → (Peanlib.AListUnionExact.insertCF Replay.exportedNegative b w (Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v s)).entries.Perm (Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v (Peanlib.AListUnionExact.insertCF Replay.exportedNegative b w s)).entries := by
  intro α β inst a b v w s h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.insertInsertNe certificate a b v w s h

theorem exact_eacf1c460b88 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s t:AList β), Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a (Peanlib.AListRecordExact.unionCF Replay.exportedNegative s t)=Peanlib.AListRecordExact.unionCF Replay.exportedNegative (Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a s) (Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a t) := by
  intro α β inst a s t
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.unionErase certificate a s t

theorem exact_af72b32ef20f : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s t:AList β}, Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v (Peanlib.AListRecordExact.unionCF Replay.exportedNegative s t)=Peanlib.AListRecordExact.unionCF Replay.exportedNegative (Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v s) t := by
  intro α β inst a v s t
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.insertUnion certificate a v s t

theorem exact_13f82098806e : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] (a:α) (s:AList β), Peanlib.AListRecordExact.extractCF Replay.exportedNegative a s=(s.lookup a,Peanlib.AListRecordExact.eraseCF Replay.exportedNegative a s) := by
  intro α β inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.extractRecord certificate a s

theorem exact_efdca0050988 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {s t u:AList β}, (List.kunion (List.kunion s.entries t.entries) u.entries).Perm (List.kunion s.entries (List.kunion t.entries u.entries)) := by
  intro α β inst s t u
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.unionAssoc certificate s t u

theorem exact_f11dd5e0b8de : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {s t:AList β}, (∀ k∈s.entries.keys,k∉t.entries.keys) → (List.kunion s.entries t.entries).Perm (List.kunion t.entries s.entries) := by
  intro α β inst s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListRecordExact.unionCommDisj certificate s t h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_428f37a8710f
#print axioms Peanlib.FinFunctionExact.exact_27473e9df37d
#print axioms Peanlib.FinFunctionExact.exact_f1d8e2e499d3
#print axioms Peanlib.FinFunctionExact.exact_dac70ff5f91d
#print axioms Peanlib.FinFunctionExact.exact_0d897c696818
#print axioms Peanlib.FinFunctionExact.exact_5ebb5d96108f
#print axioms Peanlib.FinFunctionExact.exact_140d96e626fa
#print axioms Peanlib.FinFunctionExact.exact_5ea0b1148b55
#print axioms Peanlib.FinFunctionExact.exact_24cbc202a031
#print axioms Peanlib.FinFunctionExact.exact_eacf1c460b88
#print axioms Peanlib.FinFunctionExact.exact_af72b32ef20f
#print axioms Peanlib.FinFunctionExact.exact_13f82098806e
#print axioms Peanlib.FinFunctionExact.exact_efdca0050988
#print axioms Peanlib.FinFunctionExact.exact_f11dd5e0b8de
