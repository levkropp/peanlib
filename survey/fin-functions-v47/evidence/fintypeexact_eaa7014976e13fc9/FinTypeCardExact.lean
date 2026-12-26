import FinTableSupport
import ListUnitShape
import Mathlib.Data.Fintype.Card
namespace Peanlib.FinTypeCardExact
open Peanlib.FinTableBase
open Peanlib.FinTable
open Peanlib.FinCountClean
open Peanlib.ListUnitShape
abbrev Cert := NPair FiniteCert Peanlib.FinSumClean.Cert
theorem finiteCert (c:Cert) : FiniteCert := fun no=>c (fun x _=>x no)
theorem sumCert (c:Cert) : Peanlib.FinSumClean.Cert := fun no=>c (fun _ x=>x no)
theorem foldLenShape (n k:Nat) (h:k≤n) (l:List (Fin n)) :
    (Fin.foldr.loop n List.cons k h l).length=tally unit k+l.length := by
  induction k generalizing l with
  | zero=>exact (Nat.zero_add _).symm
  | succ k ih=>
    change (Fin.foldr.loop n List.cons k (Nat.le_of_lt h) (⟨k,h⟩::l)).length=tally unit (k+1)+l.length
    rw [ih]
    change tally unit k+(l.length+1)=(tally unit k+1)+l.length
    exact (congrArg (Nat.add (tally unit k)) (Nat.add_comm l.length 1)).trans (Nat.add_assoc _ _ _).symm
theorem finRangeLength (c:Cert) (n:Nat) : (List.finRange n).length=n := by
  change (Fin.foldr.loop n List.cons n (Nat.le_refl n) []).length=n
  exact (foldLenShape n n _ []).trans ((Nat.add_zero _).trans (unitIdentity (sumCert c) n))
theorem castInj {α β:Type u} (h:α=β) : Function.Injective (cast h) := by
  cases h; intro i j e;exact e
theorem finInjective (c:Cert) : Function.Injective Fin := by
  intro m n h
  exact Nat.le_antisymm
    (leOfInjective (finiteCert c) (cast h) (castInj h))
    (leOfInjective (finiteCert c) (cast h.symm) (castInj h.symm))
theorem valHeq (c:Cert) {m n:Nat} {i:Fin m} {j:Fin n} (h:HEq i j) : i.val=j.val := by
  have e:=finInjective c (type_eq_of_heq h)
  subst n
  exact congrArg Fin.val (eq_of_heq h)
theorem castType (c:Cert) {m n:Nat} (h:Fin m=Fin n) : cast h=Fin.cast (finInjective c h) := by
  have e:=finInjective c h
  subst n
  have hr:h=rfl:=rfl
  cases hr
  rfl
end Peanlib.FinTypeCardExact
#print axioms Peanlib.FinTypeCardExact.finiteCert
#print axioms Peanlib.FinTypeCardExact.sumCert
#print axioms Peanlib.FinTypeCardExact.foldLenShape
#print axioms Peanlib.FinTypeCardExact.finRangeLength
#print axioms Peanlib.FinTypeCardExact.castInj
#print axioms Peanlib.FinTypeCardExact.finInjective
#print axioms Peanlib.FinTypeCardExact.valHeq
#print axioms Peanlib.FinTypeCardExact.castType
namespace Peanlib.FinTypeCardExact
open Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.FinTableBase
theorem filterHas {α:Type u} (p:α→Bool) (l:List α) (a:α) (h:a∈l.filter p) : p a=true := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih=>
    change a∈(match p b with | true=>b::l.filter p | false=>l.filter p) at h
    cases e:p b with
    | true=>
      rw [e] at h
      cases h with | head=>exact e | tail _ h'=>exact ih h'
    | false=>rw [e] at h;exact ih h
def prefixList (m n:Nat) : List (Fin n) := (List.finRange n).filter (fun i=>decide (i.val<m))
theorem prefixProof (m n:Nat) : ∀ i∈prefixList m n,i.val<m :=
  fun i hi=>of_decide_eq_true (filterHas (fun j:Fin n=>decide (j.val<m)) (List.finRange n) i hi)
def prefixSubtype (m n:Nat) : List {i:Fin n // i.val<m} :=
  (prefixList m n).pmap (fun i h=>⟨i,h⟩) (prefixProof m n)
theorem pmapLen {α:Type u} {β:Type v} {P:α→Prop} (f:∀ a,P a→β) (l:List α) (H:∀ a∈l,P a) :
    (l.pmap f H).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ (ih (fun x hx=>H x (.tail a hx)))
def mark (m j:Nat) : Nat := if j<m then 1 else 0
theorem foldPrefixShape (n k m:Nat) (hk:k≤n) (l:List (Fin n)) :
    ((Fin.foldr.loop n List.cons k hk l).filter (fun i=>decide (i.val<m))).length=
      tally (mark m) k+(l.filter (fun i=>decide (i.val<m))).length := by
  induction k generalizing l with
  | zero=>exact (Nat.zero_add _).symm
  | succ k ih =>
    change ((Fin.foldr.loop n List.cons k (Nat.le_of_lt hk) (⟨k,hk⟩::l)).filter (fun i=>decide (i.val<m))).length=_
    rw [ih]
    change tally (mark m) k+(match decide (k<m) with | true=>(⟨k,hk⟩:Fin n)::l.filter (fun i:Fin n=>decide (i.val<m)) | false=>l.filter (fun i:Fin n=>decide (i.val<m))).length=(tally (mark m) k+mark m k)+(l.filter (fun i=>decide (i.val<m))).length
    by_cases h:k<m
    · rw [decide_eq_true h]
      unfold mark
      rw [if_pos h]
      exact (congrArg (Nat.add (tally (mark m) k)) (Nat.add_comm _ 1)).trans (Nat.add_assoc _ _ _).symm
    · rw [decide_eq_false h]
      unfold mark
      rw [if_neg h,Nat.add_zero]
theorem tallyCongr {F G:Nat→Nat} (n:Nat) (h:∀ j<n,F j=G j) : tally F n=tally G n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (congrArg (fun x=>x+F n) (ih (fun j hj=>h j (Nat.lt_trans hj (Nat.lt_succ_self _))))).trans (congrArg (Nat.add (tally G n)) (h n (Nat.lt_succ_self _)))
theorem markExtra (m k:Nat) : tally (mark m) (m+k)=tally (mark m) m := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change tally (mark m) (m+k)+mark m (m+k)=_
    rw [ih,mark,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Nat.add_zero]
theorem prefixCard (c:Cert) (m n:Nat) (h:m≤n) : (prefixSubtype m n).length=m := by
  obtain ⟨k,he⟩:=Nat.le.dest h
  have ht:tally (mark m) n=m :=
    ((congrArg (tally (mark m)) he.symm).trans (markExtra m k)).trans ((tallyCongr m (fun j hj=>if_pos hj)).trans (unitIdentity (sumCert c) m))
  have hlen:(prefixList m n).length=m := (foldPrefixShape n n m (Nat.le_refl _) []).trans ((Nat.add_zero _).trans ht)
  exact (pmapLen _ _ _).trans hlen
end Peanlib.FinTypeCardExact
#print axioms Peanlib.FinTypeCardExact.filterHas
#print axioms Peanlib.FinTypeCardExact.prefixList
#print axioms Peanlib.FinTypeCardExact.prefixProof
#print axioms Peanlib.FinTypeCardExact.prefixSubtype
#print axioms Peanlib.FinTypeCardExact.pmapLen
#print axioms Peanlib.FinTypeCardExact.mark
#print axioms Peanlib.FinTypeCardExact.foldPrefixShape
#print axioms Peanlib.FinTypeCardExact.tallyCongr
#print axioms Peanlib.FinTypeCardExact.markExtra
#print axioms Peanlib.FinTypeCardExact.prefixCard

namespace Peanlib.FinTypeCardExact
open Peanlib.FinCountClean Peanlib.ListUnitShape

theorem filterCard (c:Cert) (m n:Nat) : (prefixList m n).length=Nat.min n m := by
  by_cases h:m≤n
  · have hm : Nat.min n m=m := by
      by_cases g:n≤m
      · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
      · exact if_neg g
    exact ((pmapLen _ _ (prefixProof m n)).symm.trans (prefixCard c m n h)).trans hm.symm
  · have hn:n≤m:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have he:tally (mark m) n=tally unit n := tallyCongr n (fun j hj=>if_pos (Nat.lt_of_lt_of_le hj hn))
    exact ((foldPrefixShape n n m (Nat.le_refl _) []).trans ((Nat.add_zero _).trans (he.trans (unitIdentity (sumCert c) n)))).trans (Nat.min_eq_left hn).symm
end Peanlib.FinTypeCardExact
#print axioms Peanlib.FinTypeCardExact.filterCard
