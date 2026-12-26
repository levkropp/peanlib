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
import Mathlib.Data.List.AList
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_26f271298887 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a:α} {s:AList β}, List.dlookup a s.entries=none ↔ a∉s.entries.keys := by
  intro α β inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.lookupNone certificate a s

theorem exact_53009b4305be : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a:α} {s:AList β}, (List.dlookup a s.entries).isSome=true ↔ a∈s.entries.keys := by
  intro α β inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.lookupSome certificate a s

theorem exact_2db4e74c6029 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a:α} {b:β a} {s:AList β}, b∈List.dlookup a s.entries ↔ Sigma.mk a b∈s.entries := by
  intro α β inst a b s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.lookupMember certificate a b s

theorem exact_0e106f43b001 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a:α} {s t:AList β}, s.entries.Perm t.entries → List.dlookup a s.entries=List.dlookup a t.entries := by
  intro α β inst a s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.lookupPerm certificate a s t h

theorem exact_32d6a3b4b004 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a b:α} {s:AList β}, b∈(List.kerase a s.entries).keys ↔ b≠a ∧ b∈s.entries.keys := by
  intro α β inst a b s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.eraseMem certificate a b s.entries s.nodupKeys

theorem exact_e780cbb3df9c : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] (a:α) (s:AList β), List.dlookup a (List.kerase a s.entries)=none := by
  intro α β inst a s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.eraseLookup certificate a s

theorem exact_056818fd8237 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a b:α} {s:AList β}, a≠b → List.dlookup a (List.kerase b s.entries)=List.dlookup a s.entries := by
  intro α β inst a b s h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.eraseLookupOther certificate a b s h

theorem exact_8106e9f786a5 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a b:α} {v:β b} (s:AList β), a∈(List.kinsert b v s.entries).keys ↔ a=b∨a∈s.entries.keys := by
  intro α β inst a b v s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.insertMem certificate a b v s

theorem exact_89f502ffda4b : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a:α} {v:β a} (s:AList β), List.dlookup a (List.kinsert a v s.entries)=some v := by
  intro α β inst a v s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.insertLookup certificate a v s

theorem exact_78653bcaa214 : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {a b:α} {v:β b} {s:AList β}, a≠b → List.dlookup a (List.kinsert b v s.entries)=List.dlookup a s.entries := by
  intro α β inst a b v s h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.insertLookupOther certificate a b v s h

theorem exact_5f92c5ce13fc : ∀ {α : Type u} {β : α → Type v} [DecidableEq α] {s:AList β} {b a:α} {v:β b}, List.dlookup a (List.kinsert b v s.entries)=none ↔ a≠b ∧ List.dlookup a s.entries=none := by
  intro α β inst s b a v
  have certificate := Replay.exportedNegative
  exact Peanlib.AListExact.insertNone certificate a b v s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_26f271298887
#print axioms Peanlib.FinFunctionExact.exact_53009b4305be
#print axioms Peanlib.FinFunctionExact.exact_2db4e74c6029
#print axioms Peanlib.FinFunctionExact.exact_0e106f43b001
#print axioms Peanlib.FinFunctionExact.exact_32d6a3b4b004
#print axioms Peanlib.FinFunctionExact.exact_e780cbb3df9c
#print axioms Peanlib.FinFunctionExact.exact_056818fd8237
#print axioms Peanlib.FinFunctionExact.exact_8106e9f786a5
#print axioms Peanlib.FinFunctionExact.exact_89f502ffda4b
#print axioms Peanlib.FinFunctionExact.exact_78653bcaa214
#print axioms Peanlib.FinFunctionExact.exact_5f92c5ce13fc
