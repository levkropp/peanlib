import RevzipExact
import InitsTailsExact
import TakeBoundaryExact
import LastBoundaryExact
import ReplicateExact
import Mathlib.Data.List.Forall2
namespace Peanlib.Forall2IndexExact
open Peanlib.NatRangeExact Peanlib.RevzipExact Peanlib.InitsTailsExact Peanlib.FinCountClean Peanlib.ListUnitShape

theorem tallyLengths {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : l.length=tally unit (l.zip r).length ∧ r.length=tally unit (l.zip r).length := by
  induction h with
  | nil=>exact ⟨rfl,rfl⟩
  | cons h1 h2 ih=>exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem lengthEq (c:RangeCert) {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : l.length=r.length := by
  have x:=tallyLengths h
  have z:=unitIdentity (sumCert c) (l.zip r).length
  exact (x.1.trans z).trans (x.2.trans z).symm

theorem zipRelation {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) {a:α} {b:β} (hm:(a,b)∈l.zip r) : R a b := by
  induction h with
  | nil=>exact False.elim (nomatch hm)
  | cons h1 h2 ih=>cases hm with | head=>exact h1 | tail _ hm=>exact ih hm

theorem zipGet {α:Type u} {β:Type v} (l:List α) (r:List β) (i:Nat) (hl:i<l.length) (hr:i<r.length) (hz:i<(l.zip r).length) : (l.zip r).get ⟨i,hz⟩=(l.get ⟨i,hl⟩,r.get ⟨i,hr⟩) := by
  induction l generalizing r i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hl)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.not_lt_zero _ hr)
    | cons b r=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih r i (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hz)

theorem getRelation (c:RangeCert) {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) (i:Nat) (hl:i<l.length) (hr:i<r.length) : R (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩) := by
  have e:=zipLen c l r (lengthEq c h)
  have hz:i<(l.zip r).length:=Eq.mpr (congrArg (Nat.lt i) e) hl
  exact zipRelation h (Eq.mp (congrArg (Membership.mem (l.zip r)) (zipGet l r i hl hr hz)) (getMem (l.zip r) ⟨i,hz⟩))

theorem fromZip {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) (h:l.length=r.length) (z:∀ {a b},(a,b)∈l.zip r→R a b) : List.Forall₂ R l r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact .nil | cons b r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact .cons (z (.head _)) (ih r (Nat.succ.inj h) (fun hm=>z (.tail _ hm)))

theorem fromGet (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) (h:l.length=r.length) (g:∀ i hl hr,R (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩)) : List.Forall₂ R l r := by
  apply fromZip R l r h
  intro a b hm
  obtain ⟨i,e⟩:=memGet hm
  have hl:i.val<l.length:=Eq.mp (congrArg (Nat.lt i.val) (zipLen c l r h)) i.isLt
  have hr:i.val<r.length:=Eq.mp (congrArg (Nat.lt i.val) h) hl
  have z: (l.get ⟨i.val,hl⟩,r.get ⟨i.val,hr⟩)=(a,b):=(zipGet l r i.val hl hr i.isLt).symm.trans e
  exact Eq.mp (congrArg₂ R (congrArg Prod.fst z) (congrArg Prod.snd z)) (g i.val hl hr)

theorem getIff (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) : List.Forall₂ R l r ↔ l.length=r.length ∧ ∀ i hl hr,R (l.get ⟨i,hl⟩) (r.get ⟨i,hr⟩) := ⟨fun h=>⟨lengthEq c h,getRelation c h⟩,fun h=>fromGet c R l r h.1 h.2⟩

theorem zipIff (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) : List.Forall₂ R l r ↔ l.length=r.length ∧ ∀ {a b},(a,b)∈l.zip r→R a b := by
  constructor
  · intro h;exact ⟨lengthEq c h,zipRelation h⟩
  · intro h
    apply fromGet c R l r h.1
    intro i hl hr
    have hz:i<(l.zip r).length:=Eq.mpr (congrArg (Nat.lt i) (zipLen c l r h.1)) hl
    exact h.2 (Eq.mp (congrArg (Membership.mem (l.zip r)) (zipGet l r i hl hr hz)) (getMem (l.zip r) ⟨i,hz⟩))

theorem zipRelationPA (c:RangeCert) {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) {a:α} {b:β} (hm:(a,b)∈l.zip r) : R a b := (zipIff c R l r).mp h |>.2 hm

theorem takeBound (c:RangeCert) {α:Type u} (l:List α) (n i:Nat) (h:i<(l.take n).length) : i<l.length := by
  rw [Peanlib.TakeBoundaryExact.takeLen c] at h
  by_cases e:n≤l.length
  · exact Nat.lt_of_lt_of_le (Eq.mp (congrArg (Nat.lt i) (show Nat.min n l.length=n from Nat.min_eq_left e)) h) e
  · exact Eq.mp (congrArg (Nat.lt i) (Peanlib.TakeBoundaryExact.minRight (Nat.le_of_lt (Nat.lt_of_not_ge e)))) h

theorem takeRelation (c:RangeCert) {α:Type u} {β:Type v} {R:α→β→Prop} (l:List α) (r:List β) (h:List.Forall₂ R l r) (n:Nat) : List.Forall₂ R (l.take n) (r.take n) := by
  apply fromGet c R
  · rw [Peanlib.TakeBoundaryExact.takeLen c,Peanlib.TakeBoundaryExact.takeLen c,lengthEq c h]
  · intro i hl hr
    have hl':=takeBound c l n i hl;have hr':=takeBound c r n i hr
    exact Eq.mpr (congrArg₂ R (getTake l n i hl hl') (getTake r n i hr hr')) (getRelation c h i hl' hr')

theorem dropBound {α:Type u} (l:List α) (n i:Nat) (h:i<(l.drop n).length) : n+i<l.length := by
  induction n generalizing l with
  | zero=>exact Eq.mpr (congrArg (fun k=>k<l.length) (Nat.zero_add i)) h
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons a l=>rw [Nat.succ_add];exact Nat.succ_lt_succ (ih l h)

theorem dropIndex {α:Type u} (l:List α) (n i:Nat) (h:i<(l.drop n).length) (hl:n+i<l.length) : (l.drop n).get ⟨i,h⟩=l.get ⟨n+i,hl⟩ := by
  induction n generalizing l with
  | zero=>
    have ne:0+i=i := Nat.zero_add i
    exact (congrArg l.get (Fin.val_inj.mp ne)).symm
  | succ n ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons a l=>
      have e:n+1+i=n+i+1:=Nat.succ_add n i
      have hz:n+i+1<(a::l).length:=Eq.mp (congrArg (fun k=>k<(a::l).length) e) hl
      have hlt:n+i<l.length:=Nat.lt_of_succ_lt_succ hz
      have t:=ih l h hlt
      have t2 : (a::l).get ⟨n+i+1,hz⟩=(a::l).get ⟨n+1+i,hl⟩ := congrArg (List.get (a::l)) (Fin.val_inj.mp e.symm)
      exact t.trans t2

theorem dropRelation (c:RangeCert) {α:Type u} {β:Type v} {R:α→β→Prop} (l:List α) (r:List β) (h:List.Forall₂ R l r) (n:Nat) : List.Forall₂ R (l.drop n) (r.drop n) := by
  apply fromGet c R
  · rw [Peanlib.TakeBoundaryExact.dropLen c,Peanlib.TakeBoundaryExact.dropLen c,lengthEq c h]
  · intro i hl hr
    have hl':=dropBound l n i hl;have hr':=dropBound r n i hr
    exact Eq.mpr (congrArg₂ R (dropIndex l n i hl hl') (dropIndex r n i hr hr')) (getRelation c h (n+i) hl' hr')

theorem takeAppend (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r s:List β) (h:List.Forall₂ R l (r++s)) : List.Forall₂ R (l.take r.length) r := by
  have e := (Peanlib.TakeBoundaryExact.takeAppPrefix r s r.length (Nat.le_refl _)).trans ((Peanlib.TakeBoundaryExact.takeSelf c r r.length).mpr (Nat.le_refl _))
  exact Eq.mp (congrArg (List.Forall₂ R (l.take r.length)) e) (takeRelation c l (r++s) h r.length)

theorem dropAppend (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r s:List β) (h:List.Forall₂ R l (r++s)) : List.Forall₂ R (l.drop r.length) s :=
  Eq.mp (congrArg (List.Forall₂ R (l.drop r.length)) (Peanlib.LastBoundaryExact.dropPrefix r s)) (dropRelation c l (r++s) h r.length)

theorem reverseMem {α:Type u} (l:List α) (a:α) (h:a∈l.reverse) : a∈l := by
  induction l with
  | nil=>exact False.elim (nomatch h)
  | cons b l ih=>
    rw [reverseCons] at h
    cases Peanlib.ReplicateExact.appendMem _ _ _ h with
    | inl h=>exact .tail _ (ih h)
    | inr h=>cases h with | head=>exact .head _ | tail _ h=>exact False.elim (nomatch h)

theorem reverseRelation (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) (h:List.Forall₂ R l r) : List.Forall₂ R l.reverse r.reverse := by
  apply (zipIff c R _ _).mpr
  have e:=lengthEq c h
  refine ⟨(reverseLen l).trans (e.trans (reverseLen r).symm),?_⟩
  intro a b hz
  exact zipRelationPA c h (reverseMem (l.zip r) (a,b) (Eq.mpr (congrArg (Membership.mem · (a,b)) (reverseZip c l r e)) hz))

theorem reverseIff (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) : List.Forall₂ R l.reverse r.reverse ↔ List.Forall₂ R l r := by
  constructor
  · intro h;have z:=reverseRelation c R l.reverse r.reverse h;rw [reverseReverse,reverseReverse] at z;exact z
  · exact reverseRelation c R l r

#print axioms zipRelationPA
#print axioms takeBound
#print axioms takeRelation
#print axioms dropBound
#print axioms dropIndex
#print axioms dropRelation
#print axioms takeAppend
#print axioms dropAppend
#print axioms reverseMem
#print axioms reverseRelation
#print axioms reverseIff
#print axioms tallyLengths
#print axioms lengthEq
#print axioms zipRelation
#print axioms zipGet
#print axioms getRelation
#print axioms fromZip
#print axioms fromGet
#print axioms getIff
#print axioms zipIff
end Peanlib.Forall2IndexExact
