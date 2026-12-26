import ReplicateExact
import Mathlib.Data.List.Basic
namespace Peanlib.ListLengthExact
open Peanlib.NatRangeExact Peanlib.ReplicateExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem lenPos (c:RangeCert) {α:Type u} (l:List α) : 0<l.length↔l≠[] := by
  constructor
  · intro h e;subst l;exact Nat.not_lt_zero _ h
  · intro h
    cases l with
    | nil=>exact False.elim (h rfl)
    | cons a l=>
      have e:=unitIdentity (sumCert c) l.length
      exact Eq.mp (congrArg (fun k=>0<k+1) e) (Nat.succ_pos _)

theorem lenSucc (c:RangeCert) {α:Type u} (l:List α) (n:Nat) : l.length=n+1↔∃ a t,a::t=l∧t.length=n := by
  constructor
  · intro h
    have ht:=(unitIdentity (sumCert c) l.length).trans h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion ht)
    | cons a l=>
      have he:tally unit l.length=n:=Nat.succ.inj ht
      exact ⟨a,l,rfl,(unitIdentity (sumCert c) l.length).symm.trans he⟩
  · intro h
    obtain ⟨a,t,e,ht⟩:=h
    exact (congrArg List.length e).symm.trans (congrArg Nat.succ ht)

theorem existsSucc (c:RangeCert) {α:Type u} (l:List α) (n:Nat) (h:l.length=n+1) : ∃ a t,l=a::t := by
  obtain ⟨a,t,e,_⟩:=(lenSucc c l n).mp h
  exact ⟨a,t,e.symm⟩

theorem lenNil {α:Type u} (l:List α) (h:l.length=0) : l=[] := by
  cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)

theorem lenTwo (c:RangeCert) {α:Type u} (l:List α) : l.length=2↔∃ a b,l=[a,b] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 1).mp h
    obtain ⟨b,r,er,hr⟩:=(lenSucc c t 0).mp ht
    have z:=lenNil r hr
    subst r;subst t;exact ⟨a,b,e.symm⟩
  · intro h;obtain ⟨a,b,e⟩:=h;subst l;rfl

theorem lenThree (c:RangeCert) {α:Type u} (l:List α) : l.length=3↔∃ a b d,l=[a,b,d] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 2).mp h
    obtain ⟨b,d,er⟩:=(lenTwo c t).mp ht
    subst t;exact ⟨a,b,d,e.symm⟩
  · intro h;obtain ⟨a,b,d,e⟩:=h;subst l;rfl

theorem lenFour (c:RangeCert) {α:Type u} (l:List α) : l.length=4↔∃ a b d e,l=[a,b,d,e] := by
  constructor
  · intro h
    obtain ⟨a,t,e,ht⟩:=(lenSucc c l 3).mp h
    obtain ⟨b,d,f,er⟩:=(lenThree c t).mp ht
    subst t;exact ⟨a,b,d,f,e.symm⟩
  · intro h;obtain ⟨a,b,d,e,f⟩:=h;subst l;rfl

theorem lenTwoHead (c:RangeCert) {α:Type u} (l:List α) (h:l≠[]) : l.length=2↔l=[l.head h,l.getLast h] := by
  constructor
  · intro e
    obtain ⟨a,b,he⟩:=(lenTwo c l).mp e
    subst l;rfl
  · intro e
    exact (lenTwo c l).mpr ⟨l.head h,l.getLast h,e⟩

theorem injLength (c:RangeCert) {α:Type u} : Function.Injective (List.length:List α→Nat)↔Subsingleton α := by
  constructor
  · intro h;constructor;intro a b
    have he:List.replicate 1 a=List.replicate 1 b := h ((card c 1 a).trans (card c 1 b).symm)
    exact rightInj c 1 (fun e=>Nat.noConfusion e) he
  · intro h l r e
    cases l with
    | nil=>exact (lenNil r e.symm).symm
    | cons a l=>
      have h1:=allReplicate a (a::l) (fun x _=>h.elim x a)
      have h2:=allReplicate a r (fun x _=>h.elim x a)
      exact h1.trans ((congrArg (fun n=>List.replicate n a) e).trans h2.symm)

theorem injLengthInst (c:RangeCert) {α:Type u} [Subsingleton α] : Function.Injective (List.length:List α→Nat) := (injLength c).mpr inferInstance
end Peanlib.ListLengthExact
#print axioms Peanlib.ListLengthExact.lenPos
#print axioms Peanlib.ListLengthExact.lenSucc
#print axioms Peanlib.ListLengthExact.existsSucc
#print axioms Peanlib.ListLengthExact.lenNil
#print axioms Peanlib.ListLengthExact.lenTwo
#print axioms Peanlib.ListLengthExact.lenThree
#print axioms Peanlib.ListLengthExact.lenFour
#print axioms Peanlib.ListLengthExact.lenTwoHead
#print axioms Peanlib.ListLengthExact.injLength
#print axioms Peanlib.ListLengthExact.injLengthInst