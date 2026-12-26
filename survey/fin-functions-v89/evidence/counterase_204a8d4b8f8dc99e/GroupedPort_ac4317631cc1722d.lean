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
import Mathlib.Data.List.AList
import Mathlib.Data.List.Sigma
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_1d7317bfefd2 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a b:α} {v:β a} {s:AList β}, b∈(List.kreplace a v s.entries).keys ↔ b∈s.entries.keys := by
  intro α β inst a b v s
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.replaceMem certificate a b v s.entries

theorem exact_18890d9c8cf7 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s t:AList β}, s.entries.Perm t.entries → (List.kreplace a v s.entries).Perm (List.kreplace a v t.entries) := by
  intro α β inst a v s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.replacePerm certificate a v h s.nodupKeys

theorem exact_613c213b68d8 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {s t:AList β}, s.entries.Perm t.entries → (List.kerase a s.entries).Perm (List.kerase a t.entries) := by
  intro α β inst a s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.erasePerm certificate a h s.nodupKeys

theorem exact_23339f0ecea4 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {a:α} {v:β a} {s t:AList β}, s.entries.Perm t.entries → (List.kinsert a v s.entries).Perm (List.kinsert a v t.entries) := by
  intro α β inst a v s t h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.insertPerm certificate a v h s.nodupKeys

theorem exact_333911716704 : ∀ {α:Type u} {β:α→Type v} [DecidableEq α] {l t r s:AList β}, l.entries.Perm t.entries → r.entries.Perm s.entries → (List.kunion l.entries r.entries).Perm (List.kunion t.entries s.entries) := by
  intro α β inst l t r s h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.unionPermAny certificate h1 h2 r.nodupKeys

theorem exact_7a1cd41f6bf9 : type_of% @List.Perm.kreplace := by
  intro α β inst a v l r nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.replacePerm certificate a v h nd

theorem exact_eac4be0a2701 : type_of% @List.Perm.kerase := by
  intro α β inst a l r nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.erasePerm certificate a h nd

theorem exact_b3bd084c60cf : type_of% @List.Perm.kinsert := by
  intro α β inst a v l r nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.insertPerm certificate a v h nd

theorem exact_3d768c7d3516 : type_of% @List.Perm.kunion_left := by
  intro α β inst l r s nd h
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.unionRightPerm certificate l h nd

theorem exact_f4abd3acbc8e : type_of% @List.Perm.kunion := by
  intro α β inst l t r s nd h1 h2
  have certificate := Replay.exportedNegative
  exact Peanlib.AListPermExact.unionPermAny certificate h1 h2 nd
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_1d7317bfefd2
#print axioms Peanlib.FinFunctionExact.exact_18890d9c8cf7
#print axioms Peanlib.FinFunctionExact.exact_613c213b68d8
#print axioms Peanlib.FinFunctionExact.exact_23339f0ecea4
#print axioms Peanlib.FinFunctionExact.exact_333911716704
#print axioms Peanlib.FinFunctionExact.exact_7a1cd41f6bf9
#print axioms Peanlib.FinFunctionExact.exact_eac4be0a2701
#print axioms Peanlib.FinFunctionExact.exact_b3bd084c60cf
#print axioms Peanlib.FinFunctionExact.exact_3d768c7d3516
#print axioms Peanlib.FinFunctionExact.exact_f4abd3acbc8e
