import RangeFoldPort
import Mathlib.Algebra.Order.Ring.GeomSum
namespace Peanlib.CloudGeomSign
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGeomRange Peanlib.CloudGroupPower
universe u
set_option linter.unusedSectionVars false
private theorem Szero {R:Type u} [Semiring R] (x:R) : sumCF (fun i=>x^i) 0=0 := rfl
private theorem Sone {R:Type u} [Semiring R] (x:R) : sumCF (fun i=>x^i) 1=1 := by
  rw [sumSucc,pow_zero,Szero,add_zero]
private theorem Stwo {R:Type u} [Semiring R] (x:R) : sumCF (fun i=>x^i) 2=x+1 := by
  rw [sumSucc,pow_one,Sone]
private theorem parityNat (n:Nat) : (∃ k:Nat,n=2*k) ∨ (∃ k:Nat,n=2*k+1) := by
  refine propagate (fun i=>(∃ k:Nat,i=2*k)∨(∃ k:Nat,i=2*k+1)) ?_ ?_ n
  · exact Or.inl ⟨0,rfl⟩
  · intro i h
    cases h with
    | inl h => obtain ⟨k,hk⟩:=h;exact Or.inr ⟨k, congrArg Nat.succ hk⟩
    | inr h =>
      obtain ⟨k,hk⟩:=h
      exact Or.inl ⟨k+1,by rw [hk,Nat.mul_succ]⟩
private theorem evenNotOdd {n:Nat} (he:∃ k:Nat,n=k+k) (ho:∃ k:Nat,n=2*k+1) : False := by
  obtain ⟨a,ha⟩:=he
  obtain ⟨b,hb⟩:=ho
  have e:2*a=2*b+1 := (Nat.two_mul a).trans (ha.symm.trans hb)
  cases Nat.lt_or_ge b a with
  | inl h =>
    have q:=Nat.mul_le_mul_left 2 h
    rw [Nat.mul_succ,e] at q
    exact Nat.not_succ_le_self _ q
  | inr h =>
    have q:=Nat.mul_le_mul_left 2 h
    rw [e] at q
    exact Nat.not_succ_le_self _ q

private theorem evenModCF (n:Nat) : n%2=0 ↔ ∃ k:Nat,n=k+k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=(Peanlib.Compare.dvdMod 2 n).mpr h
    exact ⟨k,hk.trans (Nat.two_mul k)⟩
  · intro ⟨k,hk⟩
    exact (Peanlib.Compare.dvdMod 2 n).mp ⟨k,hk.trans (Nat.two_mul k).symm⟩
def evenDecCF (n:Nat) : Decidable (∃ k:Nat,n=k+k) :=
  decidable_of_iff (n%2=0) (evenModCF n)
section Partial
variable {R:Type u} [g:Ring R] [o:PartialOrder R] [s:IsStrictOrderedRing R]
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSub : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem onePos : (0:R)<1 := by
  refine lt_of_le_of_ne s.toZeroLEOneClass.zero_le_one ?_
  intro h
  obtain ⟨a,b,hab⟩:=s.toNontrivial.exists_pair_ne
  have e (x:R) : x=0 := calc
    x=x*1 := (mul_one _).symm
    _=x*0 := congrArg (fun t:R=>x*t) h.symm
    _=0 := mul_zero _
  exact hab ((e a).trans (e b).symm)
private theorem plusLe (c:R) {a b:R} (h:a≤b) : c+a≤c+b :=
  s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ h c
private theorem plusLt (c:R) {a b:R} (h:a<b) : c+a<c+b := by
  refine lt_of_le_of_ne (plusLe c h.le) ?_
  intro e
  exact (not_le_of_gt h) (s.toIsOrderedCancelAddMonoid.le_of_add_le_add_left _ _ _ (le_of_eq e.symm))
private theorem negLt {a b:R} (h:a<b) : -b < -a := by
  have h1:=plusLt (-a) h
  rw [neg_add_cancel] at h1
  have h2:=plusLt (-b) h1
  rw [add_zero,←add_assoc,add_comm (-b) (-a),add_assoc,neg_add_cancel,add_zero] at h2
  exact h2
private theorem negPos {x:R} (h:x<0) : 0< -x := by
  have z:=plusLt (-x) h
  rw [neg_add_cancel,add_zero] at z
  exact z
private theorem negMulLt {x a b:R} (hx:x<0) (hab:a<b) : x*b<x*a := by
  have h : (-x)*a<(-x)*b := mul_lt_mul_of_pos_left hab (negPos hx)
  have h':=negLt h
  rw [←neg_mul,neg_neg,←neg_mul,neg_neg] at h'
  exact h'
private theorem mulPos (a b:R) (ha:0<a) (hb:0<b) : 0<a*b := by
  have h : a*0<a*b := mul_lt_mul_of_pos_left hb ha
  rwa [mul_zero] at h
private theorem mulNegPos {a b:R} (ha:a<0) (hb:0<b) : a*b<0 := by
  have h : a*b<0*b := mul_lt_mul_of_pos_right ha hb
  rwa [zero_mul] at h
private theorem mulNegNeg {a b:R} (ha:a<0) (hb:b<0) : 0<a*b := by
  have h:=negMulLt ha hb
  rwa [mul_zero] at h
private theorem negativeOfPlus {x:R} (hx:x+1<0) : x<0 := by
  have h:=plusLe x (s.toZeroLEOneClass.zero_le_one : (0:R)≤1)
  rw [add_zero] at h
  exact lt_of_le_of_lt h hx
private theorem recPair (x:R) (hx:x<0) (hx':0<x+1) (k:Nat) :
    0<sumCF (fun i=>x^i) (k+2) ∧ sumCF (fun i=>x^i) (k+2)<1 := by
  refine propagate (fun j=>0<sumCF (fun i=>x^i) (j+2) ∧ sumCF (fun i=>x^i) (j+2)<1) ?_ ?_ k
  · rw [show 0+2=2 from rfl,Stwo]
    have h:=plusLt 1 hx
    rw [add_zero,add_comm 1 x] at h
    exact ⟨hx',h⟩
  · intro j ih
    have h:=negMulLt hx ih.2
    rw [mul_one] at h
    have h1:=plusLt 1 h
    rw [add_comm 1 x,add_comm 1 (x*sumCF (fun i=>x^i) (j+2))] at h1
    have h2:=plusLt 1 (mulNegPos hx ih.1)
    rw [add_zero,add_comm 1 (x*sumCF (fun i=>x^i) (j+2))] at h2
    change 0<sumCF (fun i=>x^i) ((j+2)+1) ∧ sumCF (fun i=>x^i) ((j+2)+1)<1
    rw [geomShift]
    exact ⟨lt_trans hx' h1,h2⟩
theorem posAndLtOne {n:Nat} {x:R} (hx:x<0) (hx':0<x+1) (hn:1<n) :
    0<sumCF (fun i=>x^i) n ∧ sumCF (fun i=>x^i) n<1 := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ n =>
    cases n with
    | zero=> exact False.elim (Nat.lt_irrefl _ hn)
    | succ n =>exact recPair x hx hx' n
private theorem belowPair (x:R) (hx:x+1<0) (k:Nat) :
    sumCF (fun i=>x^i) (2*k+2)<0 ∧ 1<sumCF (fun i=>x^i) (2*k+3) := by
  have hx0:=negativeOfPlus hx
  refine propagate (fun j=>sumCF (fun i=>x^i) (2*j+2)<0 ∧ 1<sumCF (fun i=>x^i) (2*j+3)) ?_ ?_ k
  · have he:sumCF (fun i=>x^i) 2<0 := Stwo x ▸ hx
    have ho:=plusLt 1 (mulNegNeg hx0 he)
    rw [add_zero,add_comm 1 (x*sumCF (fun i=>x^i) 2)] at ho
    refine ⟨he,?_⟩
    change 1<sumCF (fun i=>x^i) (2+1)
    rw [geomShift];exact ho
  · intro j ih
    have h := negMulLt hx0 ih.2
    rw [mul_one] at h
    have h1:=plusLt 1 h
    rw [add_comm 1 (x*sumCF (fun i=>x^i) (2*j+3)),add_comm 1 x] at h1
    have e : 2*(j+1)+2=(2*j+3)+1 := by rw [Nat.mul_succ]
    have en : sumCF (fun i=>x^i) (2*(j+1)+2)<0 := by rw [e,geomShift];exact lt_trans h1 hx
    have f : 2*(j+1)+3=(2*(j+1)+2)+1 := rfl
    have h2:=plusLt 1 (mulNegNeg hx0 en)
    rw [add_zero,add_comm 1 (x*sumCF (fun i=>x^i) (2*(j+1)+2))] at h2
    refine ⟨en,?_⟩
    rw [f,geomShift];exact h2
private theorem belowEven {x:R} (hx:x+1<0) (k:Nat) (hk:2*k≠0) :
    sumCF (fun i=>x^i) (2*k)<0 := by
  cases k with
  | zero=>exact False.elim (hk rfl)
  | succ k=>have e:2*(k+1)=2*k+2:=Nat.mul_succ 2 k;rw [e];exact (belowPair x hx k).1
private theorem belowOdd {x:R} (hx:x+1<0) (k:Nat) :
    0<sumCF (fun i=>x^i) (2*k+1) := by
  cases k with
  | zero=>rw [show 2*0+1=1 from rfl,Sone]; exact onePos
  | succ k=>
    have e:2*(k+1)+1=2*k+3:=by rw [Nat.mul_succ]
    rw [e];exact lt_trans onePos (belowPair x hx k).2

theorem strongAlt {n:Nat} {x:R} (hx:x+1<0) (hn:1<n) :
    @ite Prop (∃ k:Nat,n=k+k) (evenDecCF n)
      (sumCF (fun i=>x^i) n<0) (1<sumCF (fun i=>x^i) n) := by
  cases parityNat n with
  | inl h =>
    obtain ⟨k,hk⟩:=h
    have he : ∃ j:Nat,n=j+j := ⟨k,hk.trans (Nat.two_mul k)⟩
    rw [if_pos he,hk]
    have hn0 : n≠0 := fun e=>Nat.not_lt_zero 1 (e ▸ hn)
    exact belowEven hx k (fun e=>hn0 (hk.trans e))
  | inr h =>
    obtain ⟨k,hk⟩:=h
    have ho : ¬∃ j:Nat,n=j+j := fun he=>evenNotOdd he ⟨k,hk⟩
    rw [if_neg ho,hk]
    cases k with
    | zero=>rw [hk] at hn;exact False.elim (Nat.lt_irrefl 1 hn)
    | succ k=>
      have e:2*(k+1)+1=2*k+3:=by rw [Nat.mul_succ]
      rw [e];exact (belowPair x hx k).2
end Partial


section Weak
variable {R:Type u} [g:Ring R] [PartialOrder R] [s:IsOrderedRing R]
local instance (priority:=4000) cleanNegW : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubW : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZeroW : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
private theorem plusLeW (c:R) {a b:R} (h:a≤b) : c+a≤c+b :=
  s.toIsOrderedAddMonoid.add_le_add_right _ _ h c
private theorem negLeW {a b:R} (h:a≤b) : -b≤ -a := by
  have h1:=plusLeW (-a) h
  rw [neg_add_cancel] at h1
  have h2:=plusLeW (-b) h1
  rw [add_zero,←add_assoc,add_comm (-b) (-a),add_assoc,neg_add_cancel,add_zero] at h2
  exact h2
private theorem negNonnegW {x:R} (h:x≤0) : 0≤ -x := by
  have z:=plusLeW (-x) h
  rw [neg_add_cancel,add_zero] at z
  exact z
private theorem negMulLeW {x a b:R} (hx:x≤0) (h:a≤b) : x*b≤x*a := by
  have h1:(-x)*a≤(-x)*b:=mul_le_mul_of_nonneg_left h (negNonnegW hx)
  have h2:=negLeW h1
  rw [←neg_mul,neg_neg,←neg_mul,neg_neg] at h2
  exact h2
private theorem mulNonnegNegW {x y:R} (hx:x≤0) (hy:y≤0) : 0≤x*y := by
  have h:=negMulLeW hx hy
  rwa [mul_zero] at h
private theorem belowWeakPair (x:R) (hx:x+1≤0) (k:Nat) :
    sumCF (fun i=>x^i) (2*k)≤0 ∧ 1≤sumCF (fun i=>x^i) (2*k+1) := by
  have h0:=plusLeW x (s.toZeroLEOneClass.zero_le_one : (0:R)≤1)
  rw [add_zero] at h0
  have hx0:=le_trans h0 hx
  refine propagate (fun j=>sumCF (fun i=>x^i) (2*j)≤0 ∧ 1≤sumCF (fun i=>x^i) (2*j+1)) ?_ ?_ k
  · exact ⟨le_rfl,by rw [show 2*0+1=1 from rfl,Sone]⟩
  · intro j ih
    have h:=negMulLeW hx0 ih.2
    rw [mul_one] at h
    have h1:=plusLeW 1 h
    rw [add_comm 1 (x*sumCF (fun i=>x^i) (2*j+1)),add_comm 1 x] at h1
    have e:2*(j+1)=(2*j+1)+1:=by rw [Nat.mul_succ]
    have he:sumCF (fun i=>x^i) (2*(j+1))≤0:=by rw [e,geomShift];exact le_trans h1 hx
    have h2:=plusLeW 1 (mulNonnegNegW hx0 he)
    rw [add_zero,add_comm 1 (x*sumCF (fun i=>x^i) (2*(j+1)))] at h2
    exact ⟨he,by rw [geomShift];exact h2⟩
theorem weakAlt {x:R} (hx:x+1≤0) (n:Nat) :
    @ite Prop (∃ k:Nat,n=k+k) (evenDecCF n)
      (sumCF (fun i=>x^i) n≤0) (1≤sumCF (fun i=>x^i) n) := by
  cases parityNat n with
  | inl h =>
    obtain ⟨k,hk⟩:=h
    have he : ∃ j:Nat,n=j+j := ⟨k,hk.trans (Nat.two_mul k)⟩
    rw [if_pos he,hk];exact (belowWeakPair x hx k).1
  | inr h =>
    obtain ⟨k,hk⟩:=h
    have ho : ¬∃ j:Nat,n=j+j := fun he=>evenNotOdd he ⟨k,hk⟩
    rw [if_neg ho,hk];exact (belowWeakPair x hx k).2
end Weak
section Linear
variable {R:Type u} [g:Ring R] [l:LinearOrder R]
local instance (priority:=4000) cleanPartialL : PartialOrder R := l.toPartialOrder
local instance (priority:=4000) cleanNegL : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubL : Sub R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=3000) cleanSubNegZeroL : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
variable [s:IsStrictOrderedRing R]
private theorem tri (a b:R) : a<b∨a=b∨b<a := @lt_trichotomy R l a b
private theorem sumPosOfPos (x:R) (hx:0<x) (k:Nat) :
    0<sumCF (fun i=>x^i) (k+1) := by
  refine propagate (fun j=>0<sumCF (fun i=>x^i) (j+1)) ?_ ?_ k
  · rw [Sone];exact onePos
  · intro j ih
    rw [geomShift]
    have h:=plusLt 1 (mulPos x (sumCF (fun i=>x^i) (j+1)) hx ih)
    rw [add_zero,add_comm 1 (x*sumCF (fun i=>x^i) (j+1))] at h
    exact lt_trans onePos h
private theorem sumPosOfZero (k:Nat) :
    0<sumCF (fun i=>(0:R)^i) (k+1) := by
  rw [geomShift,zero_mul,zero_add]
  exact onePos
private theorem posPlus {n:Nat} {x:R} (hx:0<x+1) (hn:n≠0) :
    0<sumCF (fun i=>x^i) n := by
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    obtain h|h|h:=tri x 0
    · cases n with
      | zero=>rw [Sone];exact onePos
      | succ n=>exact (recPair x h hx n).1
    · subst x;exact sumPosOfZero n
    · exact sumPosOfPos x h n
private theorem minusOnePair (k:Nat) :
    sumCF (fun i=>(-(1:R))^i) (2*k)=0 ∧ sumCF (fun i=>(-(1:R))^i) (2*k+1)=1 := by
  refine propagate (fun j=>sumCF (fun i=>(-(1:R))^i) (2*j)=0 ∧ sumCF (fun i=>(-(1:R))^i) (2*j+1)=1) ?_ ?_ k
  · exact ⟨rfl,Sone _⟩
  · intro j ih
    have e : 2*(j+1)=(2*j+1)+1 := by rw [Nat.mul_succ]
    have h:sumCF (fun i=>(-(1:R))^i) (2*(j+1))=0 := by
      rw [e,geomShift,ih.2,mul_one,neg_add_cancel]
    exact ⟨h,by rw [geomShift,h,mul_zero,zero_add]⟩
private theorem eqNegOne {x:R} (h:x+1=0) : x= -1 := by
  have e:=congrArg (fun t:R=>t+(-1)) h
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at e
  exact e
private theorem oddPos {n:Nat} {x:R} (h:∃ k:Nat,n=2*k+1) :
    0<sumCF (fun i=>x^i) n := by
  obtain ⟨k,hk⟩:=h
  rw [hk]
  obtain e|e|e:=tri (x+1) 0
  · exact belowOdd e k
  · rw [eqNegOne e,(minusOnePair k).2];exact onePos
  · exact posPlus e (fun e=>Nat.noConfusion e)
theorem geomPosPrime {n:Nat} {x:R} (hx:0<x+1) (hn:n≠0) :
    0<sumCF (fun i=>x^i) n := posPlus hx hn
theorem geomOddPos {n:Nat} {x:R} (h:∃ k:Nat,n=2*k+1) :
    0<sumCF (fun i=>x^i) n := oddPos h
theorem geomPosIff {n:Nat} {x:R} (hn:n≠0) :
    (0<sumCF (fun i=>x^i) n) ↔ (∃ k:Nat,n=2*k+1) ∨ 0<x+1 := by
  constructor
  · intro hs
    cases parityNat n with
    | inr h=>exact Or.inl h
    | inl h=>
      obtain ⟨k,hk⟩:=h
      obtain e|e|e:=tri (x+1) 0
      · rw [hk] at hs hn
        exact False.elim (not_le_of_gt (belowEven e k hn) hs.le)
      · rw [hk,eqNegOne e,(minusOnePair k).1] at hs
        exact False.elim (lt_irrefl _ hs)
      · exact Or.inr e
  · intro h
    cases h with
    | inl he=>exact oddPos he
    | inr he=>exact posPlus he hn
theorem geomZeroIff {n:Nat} {x:R} (hn:n≠0) :
    sumCF (fun i=>x^i) n=0 ↔ x= -1 ∧ (∃ k:Nat,n=k+k) := by
  constructor
  · intro hz
    have nPos : ¬0<sumCF (fun i=>x^i) n := fun h=>lt_irrefl _ (hz ▸ h)
    cases parityNat n with
    | inr h=>exact False.elim (nPos (oddPos h))
    | inl h=>
      obtain ⟨k,hk⟩:=h
      obtain e|e|e:=tri (x+1) 0
      · rw [hk] at hz hn
        exact False.elim (lt_irrefl _ (hz ▸ belowEven e k hn))
      · exact ⟨eqNegOne e,⟨k,hk.trans (Nat.two_mul k)⟩⟩
      · exact False.elim (nPos (posPlus e hn))
  · intro ⟨hx,k,hk⟩
    rw [hx,hk,←Nat.two_mul,(minusOnePair k).1]
theorem geomNeZero {n:Nat} {x:R} (hx:x≠ -1) (hn:n≠0) :
    sumCF (fun i=>x^i) n≠0 := fun h=>hx ((geomZeroIff hn).mp h).1
theorem geomNegIff {n:Nat} {x:R} (hn:n≠0) :
    sumCF (fun i=>x^i) n<0 ↔ (∃ k:Nat,n=k+k) ∧ x+1<0 := by
  constructor
  · intro h
    cases parityNat n with
    | inr ho=>exact False.elim (not_le_of_gt (oddPos ho) h.le)
    | inl he=>
      obtain ⟨k,hk⟩:=he
      refine ⟨⟨k,hk.trans (Nat.two_mul k)⟩,?_⟩
      obtain e|e|e:=tri (x+1) 0
      · exact e
      · rw [hk,eqNegOne e,(minusOnePair k).1] at h
        exact False.elim (lt_irrefl _ h)
      · exact False.elim (not_le_of_gt h (posPlus e hn).le)
  · intro ⟨⟨k,hk⟩,hx⟩
    have e:n=2*k:=hk.trans (Nat.two_mul k).symm
    rw [e] at hn ⊢
    exact belowEven hx k hn
end Linear

end Peanlib.CloudGeomSign
#print axioms Peanlib.CloudGeomSign.posAndLtOne

#print axioms Peanlib.CloudGeomSign.geomPosPrime
#print axioms Peanlib.CloudGeomSign.geomOddPos
#print axioms Peanlib.CloudGeomSign.geomPosIff
#print axioms Peanlib.CloudGeomSign.geomZeroIff
#print axioms Peanlib.CloudGeomSign.geomNeZero
#print axioms Peanlib.CloudGeomSign.geomNegIff

#print axioms Peanlib.CloudGeomSign.strongAlt
#print axioms Peanlib.CloudGeomSign.weakAlt
