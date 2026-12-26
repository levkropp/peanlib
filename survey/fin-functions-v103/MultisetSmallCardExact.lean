import ListLengthExact
import MultisetCountClean
import Mathlib.Data.Multiset.ZeroCons
namespace Peanlib.MultisetSmallCardExact
open Peanlib.ListLengthExact Peanlib.MultisetCountClean
open Peanlib.NatRangeExact Peanlib.ListUnitShape Peanlib.FinCountClean
abbrev Cert := RangeCert

def fromList {α:Type u} (l:List α) : Multiset α := Quot.mk _ l

theorem cardRead (c:Cert) {α:Type u} (l:List α) : cardCF (fromList l)=l.length :=
  (unitIdentity (sumCert c) l.length).symm.trans (unitIdentity (sumCert c) l.length)
theorem cardZero (c:Cert) (α:Type u) : cardCF (fromList ([]:List α))=0 := cardRead c []
theorem cardSingle (c:Cert) {α:Type u} (a:α) : cardCF (fromList [a])=1 := cardRead c [a]
theorem cardPair (c:Cert) {α:Type u} (a b:α) : cardCF (fromList [a,b])=2 := cardRead c [a,b]

theorem cardEqZero (c:Cert) {α:Type u} (s:Multiset α) : cardCF s=0 ↔ s=fromList [] := by
  constructor
  · refine Quot.inductionOn s ?_
    intro l h
    have hl:l.length=0:=(cardRead c l).symm.trans h
    exact congrArg fromList (lenNil l hl)
  · intro h;subst s;exact cardZero c α

theorem cardPos (c:Cert) {α:Type u} (s:Multiset α) : 0<cardCF s ↔ s≠fromList [] := by
  constructor
  · intro h e;exact Nat.not_lt_zero _ ((cardEqZero c s).mpr e ▸ h)
  · intro h;apply Nat.pos_of_ne_zero;intro e;exact h ((cardEqZero c s).mp e)

theorem cardEqOne (c:Cert) {α:Type u} (s:Multiset α) : cardCF s=1 ↔ ∃ a:α,s=fromList [a] := by
  constructor
  · refine Quot.inductionOn s ?_
    intro l h
    have hl:l.length=1:=(cardRead c l).symm.trans h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 0).mp hl
    have hz:=lenNil t ht
    subst t;exact ⟨a,congrArg fromList e.symm⟩
  · intro h;obtain ⟨a,e⟩:=h;subst s;exact cardSingle c a

theorem cardEqTwo (c:Cert) {α:Type u} (s:Multiset α) : cardCF s=2 ↔ ∃ a b:α,s=fromList [a,b] := by
  constructor
  · refine Quot.inductionOn s ?_
    intro l h
    have hl:l.length=2:=(cardRead c l).symm.trans h
    obtain ⟨a,b,e⟩:=(lenTwo c l).mp hl
    exact ⟨a,b,congrArg fromList e⟩
  · intro h;obtain ⟨a,b,e⟩:=h;subst s;exact cardPair c a b

theorem cardEqThree (c:Cert) {α:Type u} (s:Multiset α) : cardCF s=3 ↔ ∃ a b d:α,s=fromList [a,b,d] := by
  constructor
  · refine Quot.inductionOn s ?_
    intro l h
    have hl:l.length=3:=(cardRead c l).symm.trans h
    obtain ⟨a,b,d,e⟩:=(lenThree c l).mp hl
    exact ⟨a,b,d,congrArg fromList e⟩
  · intro h;obtain ⟨a,b,d,e⟩:=h;subst s;exact cardRead c [a,b,d]

theorem cardEqFour (c:Cert) {α:Type u} (s:Multiset α) : cardCF s=4 ↔ ∃ a b d e:α,s=fromList [a,b,d,e] := by
  constructor
  · refine Quot.inductionOn s ?_
    intro l h
    have hl:l.length=4:=(cardRead c l).symm.trans h
    obtain ⟨a,b,d,e,he⟩:=(lenFour c l).mp hl
    exact ⟨a,b,d,e,congrArg fromList he⟩
  · intro h;obtain ⟨a,b,d,e,he⟩:=h;subst s;exact cardRead c [a,b,d,e]
end Peanlib.MultisetSmallCardExact
#print axioms Peanlib.MultisetSmallCardExact.fromList
#print axioms Peanlib.MultisetSmallCardExact.cardRead
#print axioms Peanlib.MultisetSmallCardExact.cardZero
#print axioms Peanlib.MultisetSmallCardExact.cardSingle
#print axioms Peanlib.MultisetSmallCardExact.cardPair
#print axioms Peanlib.MultisetSmallCardExact.cardEqZero
#print axioms Peanlib.MultisetSmallCardExact.cardPos
#print axioms Peanlib.MultisetSmallCardExact.cardEqOne
#print axioms Peanlib.MultisetSmallCardExact.cardEqTwo
#print axioms Peanlib.MultisetSmallCardExact.cardEqThree
#print axioms Peanlib.MultisetSmallCardExact.cardEqFour