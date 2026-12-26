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
import Mathlib.Data.List.AList
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_7118715df7dd : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {s t:AList β}, a∈(List.kunion s.entries t.entries).keys ↔ a∈s.entries.keys∨a∈t.entries.keys := by
  intro α β inst a s t
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionMem certificate a s.entries t.entries s.nodupKeys t.nodupKeys

theorem exact_7e94a20d69da : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {s t:AList β}, a∈s.entries.keys → List.dlookup a (List.kunion s.entries t.entries)=List.dlookup a s.entries := by
  intro α β inst a s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionLookupLeft certificate a s.entries t.entries s.nodupKeys t.nodupKeys h

theorem exact_496c8a1435a3 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {s t:AList β}, a∉s.entries.keys → List.dlookup a (List.kunion s.entries t.entries)=List.dlookup a t.entries := by
  intro α β inst a s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionLookupRight certificate a s.entries t.entries s.nodupKeys t.nodupKeys h

theorem exact_a2ff30c6a26b : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s t:AList β}, v∈List.dlookup a (List.kunion s.entries t.entries) ↔ v∈List.dlookup a s.entries∨a∉s.entries.keys∧v∈List.dlookup a t.entries := by
  intro α β inst a v s t
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionLookupMem certificate a v s.entries t.entries s.nodupKeys t.nodupKeys

theorem exact_df06ce1a5d70 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s t:AList β}, List.dlookup a (List.kunion s.entries t.entries)=some v ↔ List.dlookup a s.entries=some v∨a∉s.entries.keys∧List.dlookup a t.entries=some v := by
  intro α β inst a v s t
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionLookupMem certificate a v s.entries t.entries s.nodupKeys t.nodupKeys

theorem exact_67ecb2ef489c : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s m t:AList β}, v∈List.dlookup a (List.kunion s.entries t.entries) → a∉m.entries.keys → v∈List.dlookup a (List.kunion (List.kunion s.entries m.entries) t.entries) := by
  intro α β inst a v s m t h hm
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.unionLookupMiddle certificate a v s.entries m.entries t.entries s.nodupKeys m.nodupKeys t.nodupKeys h hm

theorem exact_db3a65214669 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} (s:List (Sigma β)), List.dlookup a s.dedupKeys=List.dlookup a s := by
  intro α β inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.dedupLookup certificate a s

theorem exact_49892d51a36d : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s:AList β}, a∉s.entries.keys → List.kinsert a v s.entries=Sigma.mk a v::s.entries := by
  intro α β inst a v s h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.insertAbsent certificate a v s h

theorem exact_a2ab7c6783db : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s:AList β} (h:a∉s.entries.keys), Peanlib.AListUnionExact.insertCF Replay.exportedNegative a v s=Peanlib.AListUnionExact.consCF a v s h := by
  intro α β inst a v s h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.insertAbsentRecord certificate a v s h

theorem exact_40bc6215853e : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] (p:Sigma β) (l:List (Sigma β)) (h:(p::l).NodupKeys), (⟨p::l,h⟩:AList β)=Peanlib.AListUnionExact.insertCF Replay.exportedNegative p.1 p.2 (Peanlib.AListUnionExact.tailCF p l h) := by
  intro α β inst p l h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListUnionExact.mkConsInsert certificate p l h
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_7118715df7dd
#print axioms Peanlib.FinFunctionExact.exact_7e94a20d69da
#print axioms Peanlib.FinFunctionExact.exact_496c8a1435a3
#print axioms Peanlib.FinFunctionExact.exact_a2ff30c6a26b
#print axioms Peanlib.FinFunctionExact.exact_df06ce1a5d70
#print axioms Peanlib.FinFunctionExact.exact_67ecb2ef489c
#print axioms Peanlib.FinFunctionExact.exact_db3a65214669
#print axioms Peanlib.FinFunctionExact.exact_49892d51a36d
#print axioms Peanlib.FinFunctionExact.exact_a2ab7c6783db
#print axioms Peanlib.FinFunctionExact.exact_40bc6215853e
