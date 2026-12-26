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
import ListUnitShape
import MultisetCountClean
import NatRangeExact
import NatRangeSubperm
import ReplicateExact
import ListLengthExact
import MultisetSmallCardExact
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.ZeroCons
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_c476b390d2d9 : ∀ {α:Type u} (l:List α), Peanlib.MultisetCountClean.cardCF (Peanlib.MultisetSmallCardExact.fromList l)=l.length := by
  intro α l
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardRead certificate l

theorem exact_c269272252fd : ∀ {α:Type u}, Peanlib.MultisetCountClean.cardCF (Peanlib.MultisetSmallCardExact.fromList ([]:List α))=0 := by
  intro α
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardZero certificate α

theorem exact_f81209d110f4 : ∀ {α:Type u} (a:α), Peanlib.MultisetCountClean.cardCF (Peanlib.MultisetSmallCardExact.fromList [a])=1 := by
  intro α a
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardSingle certificate a

theorem exact_5396790ff9d5 : ∀ {α:Type u} (a b:α), Peanlib.MultisetCountClean.cardCF (Peanlib.MultisetSmallCardExact.fromList [a,b])=2 := by
  intro α a b
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardPair certificate a b

theorem exact_98f57acb8927 : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.cardCF s=0 ↔ s=Peanlib.MultisetSmallCardExact.fromList [] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardEqZero certificate s

theorem exact_1b35ece509a6 : ∀ {α:Type u} {s:Multiset α}, 0<Peanlib.MultisetCountClean.cardCF s ↔ s≠Peanlib.MultisetSmallCardExact.fromList [] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardPos certificate s

theorem exact_3fc09367838f : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.cardCF s=1 ↔ ∃ a:α,s=Peanlib.MultisetSmallCardExact.fromList [a] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardEqOne certificate s

theorem exact_013a50d3c269 : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.cardCF s=2 ↔ ∃ a b:α,s=Peanlib.MultisetSmallCardExact.fromList [a,b] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardEqTwo certificate s

theorem exact_dc53c7418255 : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.cardCF s=3 ↔ ∃ a b d:α,s=Peanlib.MultisetSmallCardExact.fromList [a,b,d] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardEqThree certificate s

theorem exact_72896fd29b9e : ∀ {α:Type u} {s:Multiset α}, Peanlib.MultisetCountClean.cardCF s=4 ↔ ∃ a b d e:α,s=Peanlib.MultisetSmallCardExact.fromList [a,b,d,e] := by
  intro α s
  have certificate := Replay.exportedNegative
  exact Peanlib.MultisetSmallCardExact.cardEqFour certificate s
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_c476b390d2d9
#print axioms Peanlib.FinFunctionExact.exact_c269272252fd
#print axioms Peanlib.FinFunctionExact.exact_f81209d110f4
#print axioms Peanlib.FinFunctionExact.exact_5396790ff9d5
#print axioms Peanlib.FinFunctionExact.exact_98f57acb8927
#print axioms Peanlib.FinFunctionExact.exact_1b35ece509a6
#print axioms Peanlib.FinFunctionExact.exact_3fc09367838f
#print axioms Peanlib.FinFunctionExact.exact_013a50d3c269
#print axioms Peanlib.FinFunctionExact.exact_dc53c7418255
#print axioms Peanlib.FinFunctionExact.exact_72896fd29b9e
