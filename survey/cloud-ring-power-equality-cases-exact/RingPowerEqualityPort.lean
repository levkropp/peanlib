import GroupPowerPort
import ZeroPower
import PowerSignPort
import Mathlib.Algebra.Order.Ring.Abs
namespace Peanlib.CloudRingPowerEquality
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
private theorem parity (n:Nat) : Even n ∨ ∃ k:Nat,n=2*k+1 := by
  refine propagate (fun k=>Even k ∨ ∃ j:Nat,k=2*j+1) ?_ ?_ n
  · exact Or.inl ⟨0,rfl⟩
  · intro k h
    cases h with
    | inl he=>
      obtain ⟨j,hj⟩:=he
      exact Or.inr ⟨j,congrArg (fun t:Nat=>t+1) (hj.trans (Nat.two_mul j).symm)⟩
    | inr ho=>
      obtain ⟨j,hj⟩:=ho
      refine Or.inl ⟨j+1,?_⟩
      calc
        k+1=2*(j+1):=by rw [hj,Nat.mul_succ]
        _=(j+1)+(j+1):=Nat.two_mul _
variable {R:Type u} [g:Ring R] [o:LinearOrder R] [s:IsStrictOrderedRing R]
local instance (priority:=4000) cleanPO : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanSemi : Semiring R := g.toSemiring
local instance (priority:=4000) cleanMWZ : MonoidWithZero R := cleanSemi.toMonoidWithZero
local instance (priority:=4000) cleanM : Monoid R := cleanMWZ.toMonoid
local instance (priority:=4000) cleanNeg : Neg R := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanSubNegZero : SubNegZeroMonoid R where
  toSubNegMonoid := g.toAddGroupWithOne.toAddGroup.toSubNegMonoid
  neg_zero := by
    let ag := g.toAddGroupWithOne.toAddGroup
    let z := ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.toZero.zero
    exact (ag.toSubNegMonoid.toAddMonoid.toAddZeroClass.add_zero (ag.toSubNegMonoid.toNeg.neg z)).symm.trans (ag.neg_add_cancel z)
local instance (priority:=4000) cleanL : PosMulStrictMono R := s.toPosMulStrictMono
local instance (priority:=4000) cleanR : MulPosStrictMono R := s.toMulPosStrictMono
local instance (priority:=4000) cleanZO : ZeroLEOneClass R := s.toZeroLEOneClass
local instance (priority:=4000) weakRight : MulPosMono R where
  mul_le_mul_of_nonneg_right c hc a b hab := by
    by_cases he:c=0
    · subst c;rw [mul_zero,mul_zero]
    · by_cases eq:a=b
      · subst b;exact le_rfl
      · exact le_of_lt (mul_lt_mul_of_pos_right (lt_of_le_of_ne hab eq) (lt_of_le_of_ne hc (fun h=>he h.symm)))
local instance (priority:=4000) cleanOrdered : IsOrderedRing R where
  toIsOrderedAddMonoid := s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid
  toZeroLEOneClass := s.toZeroLEOneClass
  toMulPosMono := weakRight
  toPosMulMono := ⟨by
    intro a ha b c hbc
    by_cases e:a=0
    · subst a;rw [zero_mul,zero_mul]
    · by_cases e':b=c
      · subst c;exact le_rfl
      · exact le_of_lt (s.toPosMulStrictMono.mul_lt_mul_of_pos_left (lt_of_le_of_ne ha (fun h=>e h.symm)) (lt_of_le_of_ne hbc e'))⟩
local instance (priority:=4000) cleanExistsAdd : ExistsAddOfLE R where
  exists_add_of_le {a b} h := by
    refine ⟨b+(-a),?_⟩
    rw [←add_assoc,add_comm a b,add_assoc,add_neg_cancel,add_zero]
private theorem negNonneg {a:R} (ha:a≤0) : 0≤-a := by
  have e:=s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left a 0 ha (-a)
  rw [add_neg_cancel,zero_add] at e;exact e
private theorem negSq (a:R) : (-a)^2=a^2 := by rw [pow_succ,pow_one,pow_succ,pow_one,neg_mul,mul_neg,neg_neg]
private theorem evenNeg (a:R) {n:Nat} (h:Even n) : (-a)^n=a^n := by
  obtain ⟨k,rfl⟩:=h
  rw [←Nat.two_mul,mulPower,mulPower,negSq]
private theorem oddNeg (a:R) {n:Nat} (h:∃ k:Nat,n=2*k+1) : (-a)^n= -(a^n) := by
  obtain ⟨k,rfl⟩:=h
  rw [pow_succ,pow_succ,mulPower,mulPower,negSq,mul_neg]
private theorem baseEq {a b:R} {n:Nat} (ha:0≤a) (hb:0≤b) (hn:n≠0) (h:a^n=b^n) : a=b := by
  by_cases e:a=b
  · exact e
  · rcases o.le_total a b with q|q
    · have hl:=lt_of_le_of_ne q e
      have hp:=Peanlib.CloudZeroPower.baseLt hl ha hn
      rw [h] at hp;exact False.elim (lt_irrefl _ hp)
    · have hl:=lt_of_le_of_ne q (fun e'=>e e'.symm)
      have hp:=Peanlib.CloudZeroPower.baseLt hl hb hn
      rw [h] at hp;exact False.elim (lt_irrefl _ hp)
private theorem oddInject {a b:R} {n:Nat} (ho:∃ k:Nat,n=2*k+1) (h:a^n=b^n) : a=b :=
  Peanlib.CloudPowerSign.oddInjective ho h
private theorem posNoNeg {a:R} (hp:0<a) : ¬0≤-a := by
  intro h
  have e:=s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left 0 (-a) h a
  rw [zero_add,neg_add_cancel] at e
  exact not_lt_of_ge e hp
private theorem oneNZ : (1:R)≠0 := by
  intro e
  obtain ⟨x,y,hxy⟩:=s.toNontrivial.exists_pair_ne
  have h (z:R):z=0:=by
    calc z=z*1:=(mul_one z).symm
      _=z*0:=congrArg (fun b:R=>z*b) e
      _=0:=mul_zero z
  exact hxy ((h x).trans (h y).symm)
variable {a b:R} {n:Nat}
theorem powEqCasesNZ (hn:n≠0) : a^n=b^n ↔ a=b ∨ a= -b ∧ Even n := by
  constructor
  · intro h
    rcases parity n with he|ho
    · rcases o.le_total 0 a with ha|ha
      · rcases o.le_total 0 b with hb|hb
        · exact Or.inl (baseEq ha hb hn h)
        · exact Or.inr ⟨baseEq ha (negNonneg hb) hn (h.trans (evenNeg b he).symm),he⟩
      · rcases o.le_total 0 b with hb|hb
        · have q:=baseEq (negNonneg ha) hb hn ((evenNeg a he).trans h)
          exact Or.inr ⟨(neg_neg a).symm.trans (congrArg Neg.neg q),he⟩
        · have q:=baseEq (negNonneg ha) (negNonneg hb) hn ((evenNeg a he).trans (h.trans (evenNeg b he).symm))
          exact Or.inl ((neg_neg a).symm.trans ((congrArg Neg.neg q).trans (neg_neg b)))
    · exact Or.inl (oddInject ho h)
  · intro h
    rcases h with e|⟨e,he⟩
    · exact congrArg (fun x:R=>x^n) e
    · exact (congrArg (fun x:R=>x^n) e).trans (evenNeg b he)
theorem powEqCases : a^n=b^n ↔ n=0 ∨ a=b ∨ a= -b ∧ Even n := by
  cases n with
  | zero=>exact ⟨fun _=>Or.inl rfl,fun _=>by rw [pow_zero,pow_zero]⟩
  | succ k=>
    have h:=powEqCasesNZ (a:=a) (b:=b) (n:=k+1) (fun h=>Nat.noConfusion h)
    exact ⟨fun e=>Or.inr (h.mp e),fun e=>e.elim (fun eq=>False.elim (Nat.noConfusion eq)) h.mpr⟩
theorem powOneCasesNZ (hn:n≠0) : a^n=1 ↔ a=1 ∨ a= -1 ∧ Even n := by
  have e:=powEqCasesNZ (a:=a) (b:=1) hn
  rw [onePower] at e;exact e
theorem powOneCases : a^n=1 ↔ n=0 ∨ a=1 ∨ a= -1 ∧ Even n := by
  have e:=powEqCases (a:=a) (b:=1) (n:=n)
  rw [onePower] at e;exact e
theorem powNegEq (hb:b≠0) : a^n= -(b^n) ↔ a= -b ∧ (∃ k:Nat,n=2*k+1) := by
  constructor
  · intro h
    rcases parity n with he|ho
    · have hnneg:=Peanlib.CloudPowerSign.evenNonneg he a
      have hp:=Peanlib.CloudPowerSign.evenPos he hb
      rw [h] at hnneg
      exact False.elim (posNoNeg hp hnneg)
    · exact ⟨oddInject ho (h.trans (oddNeg b ho).symm),ho⟩
  · intro ⟨e,ho⟩
    exact (congrArg (fun x:R=>x^n) e).trans (oddNeg b ho)
theorem powNegOne : a^n= -1 ↔ a= -1 ∧ (∃ k:Nat,n=2*k+1) := by
  have e:=powNegEq (a:=a) (b:=1) (n:=n) oneNZ
  rw [onePower] at e;exact e
local instance (priority:=4000) cleanMax : Max R := o.toMax
local instance (priority:=4000) cleanDecLE : DecidableLE R := o.toDecidableLE
private def absCF (a:R) : R := max a (-a)
private theorem maxR {a b:R} (h:a≤b) : max a b=b := by rw [o.max_def,if_pos h]
private theorem maxL {a b:R} (h:b≤a) : max a b=a := by
  by_cases k:a≤b
  · exact (maxR k).trans (le_antisymm h k)
  · rw [o.max_def,if_neg k]
private theorem negOneLeOne : -(1:R)≤1 := by
  have h:=s.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left 0 1 (ZeroLEOneClass.zero_le_one : (0:R)≤1) (-1)
  rw [zero_add,add_neg_cancel] at h
  exact le_trans h ZeroLEOneClass.zero_le_one
private theorem absOneIff (a:R) : absCF a=1↔a=1∨a= -1 := by
  constructor
  · intro h
    unfold absCF at h
    rcases o.le_total a (-a) with e|e
    · rw [maxR e] at h
      exact Or.inr ((neg_neg a).symm.trans (congrArg Neg.neg h))
    · rw [maxL e] at h
      exact Or.inl h
  · intro h
    rcases h with e|e
    · rw [e];exact maxL negOneLeOne
    · rw [e];unfold absCF;rw [neg_neg];exact maxR negOneLeOne
theorem absPowOne (a:R) (hn:n≠0) : absCF (a^n)=1↔absCF a=1 := by
  constructor
  · intro h
    apply (absOneIff a).mpr
    rcases (absOneIff (a^n)).mp h with e|e
    · rcases (powOneCasesNZ (a:=a) hn).mp e with q|⟨q,_⟩
      · exact Or.inl q
      · exact Or.inr q
    · exact Or.inr ((powNegOne (a:=a)).mp e).1
  · intro h
    apply (absOneIff (a^n)).mpr
    rcases (absOneIff a).mp h with e|e
    · rw [e,onePower];exact Or.inl rfl
    · rcases parity n with he|ho
      · exact Or.inl ((powOneCasesNZ (a:=a) hn).mpr (Or.inr ⟨e,he⟩))
      · exact Or.inr ((powNegOne (a:=a)).mpr ⟨e,ho⟩)
end Peanlib.CloudRingPowerEquality
