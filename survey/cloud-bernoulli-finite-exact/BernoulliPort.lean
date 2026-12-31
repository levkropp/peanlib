import PowerSignPort
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.NoncommRing
namespace Peanlib.CloudBernoulli
open Peanlib.CloudNatCastMapPrime
universe u
variable {R:Type u} [s:Semiring R] [o:PartialOrder R]
local instance (priority:=4000) cleanPre : Preorder R := o.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [r:IsOrderedRing R] {a:R}
private theorem castNonneg (n:Nat) : 0≤(n:R) := by
  refine propagate (fun k=>0≤(k:R)) ?_ ?_ n
  · rw [Nat.cast_zero]
  · intro k ih;rw [Nat.cast_succ];exact add_nonneg ih r.toZeroLEOneClass.zero_le_one
private theorem castAdd (m n:Nat): ((m+n:Nat):R)=(m:R)+(n:R) := by
  refine propagate (fun n=>((m+n:Nat):R)=(m:R)+(n:R)) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih;change ((m+k+1:Nat):R)=(m:R)+((k+1:Nat):R)
    rw [Nat.cast_succ,Nat.cast_succ,ih,add_assoc]
private theorem mulCastStep (n:Nat) (a:R) :
    (1+(n:R)*a)*(1+a)^2=1+((n+2:Nat):R)*a+(a^2+((n:R)*a^2)*(((2:Nat):R)+a)) := by
  rw [castAdd]
  have eNat:((2:Nat):R)=1+1:=by rw [Nat.cast_succ,Nat.cast_one]
  rw [eNat]
  simp only [pow_succ,pow_zero,one_mul,mul_one,add_mul,mul_add,mul_assoc]
  simp only [add_assoc]
  rw [add_left_comm ((n:R)*(a*a)) a,add_left_comm ((n:R)*(a*a)) (a*a),add_left_comm ((n:R)*(a*a)) (a*a)]
theorem bernoulliAux (Hsq:0≤a^2) (Hsq':0≤(1+a)^2) (H:0≤((2:Nat):R)+a) (n:Nat) :
    1+(n:R)*a≤(1+a)^n := by
  have aux : ∀ n:Nat, (1+(n:R)*a≤(1+a)^n) ∧ (1+((n+1:Nat):R)*a≤(1+a)^(n+1)) := by
    intro n
    refine propagate (fun n=>(1+(n:R)*a≤(1+a)^n) ∧ (1+((n+1:Nat):R)*a≤(1+a)^(n+1))) ?_ ?_ n
    · constructor
      · rw [Nat.cast_zero,zero_mul,add_zero,pow_zero]
      · rw [Nat.cast_one,one_mul,pow_one]
    · intro k ih
      refine ⟨ih.2,?_⟩
      have hB:0≤a^2+((k:R)*a^2)*(((2:Nat):R)+a):=add_nonneg Hsq (mul_nonneg (mul_nonneg (castNonneg k) Hsq) H)
      calc
        _≤1+((k+2:Nat):R)*a+(a^2+((k:R)*a^2)*(((2:Nat):R)+a)):=le_add_of_nonneg_right hB
        _=(1+(k:R)*a)*(1+a)^2:=(mulCastStep k a).symm
        _≤(1+a)^k*(1+a)^2:=mul_le_mul_of_nonneg_right ih.1 Hsq'
        _=(1+a)^(k+1+1):=by rw [pow_succ (1+a) 1,pow_one,pow_succ (1+a) (k+1),pow_succ (1+a) k,mul_assoc]
  exact (aux n).1
end Peanlib.CloudBernoulli

namespace Peanlib.CloudBernoulliLinear
open Peanlib.CloudPowerSign Peanlib.CloudBernoulli
universe u
section Semiring
variable {R:Type u} [s:Semiring R] [o:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [IsOrderedRing R] [ExistsAddOfLE R] {a:R}
theorem bernoulliLinear (H:0≤((2:Nat):R)+a) (n:Nat) : 1+(n:R)*a≤(1+a)^n :=
  bernoulliAux (evenNonneg ⟨1,rfl⟩ a) (evenNonneg ⟨1,rfl⟩ (1+a)) H n
end Semiring
section Ring
variable {R:Type u} [s:Ring R] [o:LinearOrder R]
local instance (priority:=4000) cleanSemiring : Semiring R := s.toSemiring
local instance (priority:=4000) cleanPartialRing : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPreRing : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLERing : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLTRing : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanAWRing : AddMonoidWithOne R := s.toSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCastRing : NatCast R := cleanAWRing.toNatCast
local instance (priority:=4000) cleanAG : AddCommGroup R := s.toAddCommGroup
local instance (priority:=4000) cleanAddGroup : AddGroup R := cleanAG.toAddGroup
local instance (priority:=4000) cleanSubNeg : SubNegMonoid R := cleanAddGroup.toSubNegMonoid
local instance (priority:=4000) cleanNeg : Neg R := cleanSubNeg.toNeg
local instance (priority:=4000) cleanSub : Sub R := cleanSubNeg.toSub
variable [r:IsStrictOrderedRing R] {a:R}
local instance (priority:=4000) cleanOR : IsOrderedRing R := Peanlib.CloudPowerSign.cleanOrdered
private theorem addSubCancel (a b:R) : a+(b-a)=b := by
  rw [sub_eq_add_neg, add_comm a, add_assoc, neg_add_cancel, add_zero]
private theorem negDouble : -((1:R)+1)= -(1:R)+ -(1:R) := by
  let x:R:=1+1
  let y:R:= -1 + -1
  have h:x+y=0:=by
    dsimp [x,y]
    rw [add_assoc,add_left_comm (1:R) (-(1:R)),←add_assoc,add_neg_cancel,zero_add]
  have e:x+(-x)=x+y:=(add_neg_cancel x).trans h.symm
  calc
    -x=0+(-x):=(zero_add _).symm
    _=(-x+x)+(-x):=congrArg (fun z:R=>z+(-x)) (neg_add_cancel x).symm
    _= -x+(x+(-x)):=add_assoc _ _ _
    _= -x+(x+y):=congrArg (fun z:R=> -x+z) e
    _= (-x+x)+y:=(add_assoc _ _ _).symm
    _=0+y:=congrArg (fun z:R=>z+y) (neg_add_cancel x)
    _=y:=zero_add _
local instance (priority:=4000) cleanExists : ExistsAddOfLE R := ⟨fun {a b} _ => ⟨b-a,(addSubCancel a b).symm⟩⟩
theorem bernoulliNeg (H: -((2:Nat):R)≤a) (n:Nat) : 1+(n:R)*a≤(1+a)^n := by
  have h:=r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_right _ _ H ((2:Nat):R)
  rw [add_neg_cancel] at h
  exact bernoulliLinear h n
theorem bernoulliSub (H: -(1:R)≤a) (n:Nat) : 1+(n:R)*(a-1)≤a^n := by
  have h:=r.toIsOrderedCancelAddMonoid.toIsOrderedAddMonoid.add_le_add_left _ _ H (-(1:R))
  have e:((2:Nat):R)=1+1:=by rw [Nat.cast_succ,Nat.cast_one]
  rw [←negDouble,←e,←sub_eq_add_neg] at h
  have q:=bernoulliNeg h n
  rw [addSubCancel] at q
  exact q
end Ring
end Peanlib.CloudBernoulliLinear
