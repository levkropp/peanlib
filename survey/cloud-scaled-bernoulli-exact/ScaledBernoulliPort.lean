import PowerSignPort
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Abel
namespace Peanlib.CloudScaledBernoulli
open Peanlib.CloudNatCastMapPrime Peanlib.CloudPowerSign
universe u
variable {R:Type u} [s:Semiring R] [o:PartialOrder R]
local instance (priority:=4000) cleanPre : Preorder R := o.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [r:IsOrderedRing R] {a b:R}
private theorem castNonneg (n:Nat) : 0≤(n:R) := by
  refine propagate (fun k=>0≤(k:R)) ?_ ?_ n
  · rw [Nat.cast_zero]
  · intro k ih;rw [Nat.cast_succ];exact add_nonneg ih r.toZeroLEOneClass.zero_le_one
private theorem castAdd (m n:Nat): ((m+n:Nat):R)=(m:R)+(n:R) := by
  refine propagate (fun n=>((m+n:Nat):R)=(m:R)+(n:R)) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih;rw [Nat.add_succ,Nat.cast_succ,Nat.cast_succ,ih,add_assoc]
private theorem castCommuteCF (n:Nat) (a:R) : Commute (n:R) a := by
  refine propagate (fun k=>Commute (k:R) a) ?_ ?_ n
  · rw [Nat.cast_zero]
    change (0:R)*a=a*0
    rw [zero_mul,mul_zero]
  · intro k ih
    change ((k+1:Nat):R)*a=a*((k+1:Nat):R)
    rw [Nat.cast_succ,add_mul,mul_add,one_mul,mul_one,ih.eq]
private theorem powerCommuteCF (h:Commute a b) (n:Nat) : Commute (a^n) b := by
  refine propagate (fun k=>Commute (a^k) b) ?_ ?_ n
  · change a^0*b=b*a^0;rw [pow_zero,one_mul,mul_one]
  · intro k ih
    change a^(k+1)*b=b*a^(k+1)
    rw [pow_succ,mul_assoc,h.eq,←mul_assoc,ih.eq,mul_assoc]
private theorem powNonnegCF (ha:0≤a) (n:Nat) : 0≤a^n := by
  refine propagate (fun k=>0≤a^k) ?_ ?_ n
  · rw [pow_zero];exact r.toZeroLEOneClass.zero_le_one
  · intro k ih;rw [pow_succ];exact mul_nonneg ih ha
private theorem powAddCF (a:R) (m n:Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun k=>a^(m+k)=a^m*a^k) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih;rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]
private theorem leftSuccCF (a:R) (n:Nat) : a^(n+1)=a*a^n := by
  calc
    a^(n+1)=a^(1+n) := congrArg (fun k:Nat=>a^k) (Nat.add_comm n 1)
    _=a*a^n := by rw [powAddCF,pow_one]
private theorem leftCommCF (x y:R) (h:Commute x y) (z:R) : x*(y*z)=y*(x*z) :=
  (mul_assoc x y z).symm.trans ((congrArg (fun v=>v*z) h.eq).trans (mul_assoc y x z))
private theorem squareExpansion (h:Commute a b) :
    a^2+((2:Nat):R)*a*b+b^2=(a+b)^2 := by
  have h2:((2:Nat):R)=1+1:=by rw [Nat.cast_succ,Nat.cast_one]
  rw [h2]
  simp only [pow_succ,pow_zero,one_mul,mul_one,add_mul,mul_add,h.eq,add_assoc,-eq_self]
  rfl
private theorem scaledStep (h:Commute a b) (n:Nat) :
    a^(n+3)+((n+3:Nat):R)*a^(n+2)*b+
      (((n+1:Nat):R)*(b^2*(((2:Nat):R)*a+b)*a^n)+a^(n+1)*b^2)
      = (a+b)^2*(a^(n+1)+((n+1:Nat):R)*a^n*b) := by
  -- Expand the n-dependent scalar and the two successor powers. Use locally
  -- constructed finite commutation of natural casts and a's powers with b.
  have h2:((2:Nat):R)=1+1:=by rw [Nat.cast_succ,Nat.cast_one]
  have h3:((3:Nat):R)=1+1+1:=by rw [Nat.cast_succ,h2]
  have ha := powerCommuteCF h n
  have htA := powerCommuteCF (show Commute a a from rfl) n
  have hc := castCommuteCF n a
  have hd := castCommuteCF n b
  have ht := castCommuteCF n (a^n)
  simp only [castAdd,h2,h3,Nat.cast_one,leftSuccCF,pow_zero,one_mul,mul_one,
    add_mul,mul_add,mul_assoc,h.eq,leftCommCF _ _ h,ha.eq,leftCommCF _ _ ha,htA.eq,leftCommCF _ _ htA,
    hc.symm.eq,leftCommCF _ _ hc.symm,hd.symm.eq,leftCommCF _ _ hd.symm,ht.symm.eq,leftCommCF _ _ ht.symm,-eq_self]
  simp only [add_assoc,add_left_comm,add_comm,-eq_self]
  rfl
private def expr (a b:R) (n:Nat) : R := a^n+(n:R)*a^(n-1)*b
theorem scaledCore (Hcomm:Commute a b) (ha:0≤a)
    (Hsq:0≤b^2) (Hsq':0≤(a+b)^2) (H:0≤((2:Nat):R)*a+b) :
    ∀ n:Nat, expr a b n≤(a+b)^n := by
  have at0 : expr a b 0≤(a+b)^0 := by
    unfold expr
    rw [Nat.cast_zero,pow_zero,pow_zero,zero_mul,zero_mul,add_zero]
  have at1 : expr a b 1≤(a+b)^1 := by
    unfold expr
    rw [Nat.cast_one,pow_one,pow_one]
    change a+1*a^0*b≤a+b
    rw [pow_zero,one_mul,one_mul]
  have at2 : expr a b 2≤(a+b)^2 := by
    change a^2+((2:Nat):R)*a^1*b≤(a+b)^2
    rw [pow_one]
    exact le_trans (le_add_of_nonneg_right Hsq) (le_of_eq (squareExpansion Hcomm))
  have run : ∀ n:Nat, (expr a b n≤(a+b)^n) ∧ (expr a b (n+1)≤(a+b)^(n+1)) := by
    intro n
    refine propagate (fun n=>(expr a b n≤(a+b)^n) ∧ (expr a b (n+1)≤(a+b)^(n+1))) ⟨at0,at1⟩ ?_ n
    intro k ih
    refine ⟨ih.2,?_⟩
    cases k with
    | zero=>exact at2
    | succ k=>
      have remainder : 0≤(((k+1:Nat):R)*(b^2*(((2:Nat):R)*a+b)*a^k)+a^(k+1)*b^2) :=
        add_nonneg (mul_nonneg (castNonneg (k+1)) (mul_nonneg (mul_nonneg Hsq H) (powNonnegCF ha k)))
          (mul_nonneg (powNonnegCF ha (k+1)) Hsq)
      change a^(k+3)+((k+3:Nat):R)*a^(k+2)*b≤(a+b)^(k+3)
      calc
        _≤a^(k+3)+((k+3:Nat):R)*a^(k+2)*b+
             (((k+1:Nat):R)*(b^2*(((2:Nat):R)*a+b)*a^k)+a^(k+1)*b^2) := le_add_of_nonneg_right remainder
        _=(a+b)^2*(a^(k+1)+((k+1:Nat):R)*a^k*b) := scaledStep Hcomm k
        _≤(a+b)^2*(a+b)^(k+1) := mul_le_mul_of_nonneg_left ih.1 Hsq'
        _=(a+b)^(k+3) := by
          rw [←powAddCF]
          exact congrArg (fun n:Nat=>(a+b)^n) (Nat.add_comm 2 (k+1))
  exact fun n=>(run n).1
theorem scaledCommute (Hcomm:Commute a b) (ha:0≤a)
    (Hsq:0≤b^2) (Hsq':0≤(a+b)^2) (H:0≤((2:Nat):R)*a+b) :
    ∀ n:Nat,a^n+(n:R)*a^(n-1)*b≤(a+b)^n :=
  scaledCore Hcomm ha Hsq Hsq' H
end Peanlib.CloudScaledBernoulli

namespace Peanlib.CloudScaledBernoulliCorollaries
open Peanlib.CloudScaledBernoulli Peanlib.CloudPowerSign
universe u
section Partial
variable {R:Type u} [s:CommSemiring R] [o:PartialOrder R]
local instance (priority:=4000) cleanSemi : Semiring R := s.toSemiring
local instance (priority:=4000) cleanPre : Preorder R := o.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPreorder.toLE
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := cleanSemi.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [IsOrderedRing R] {a b:R}
theorem scaledComm (ha:0≤a) (Hsq:0≤b^2) (Hsq':0≤(a+b)^2)
    (H:0≤((2:Nat):R)*a+b) (n:Nat) : a^n+(n:R)*a^(n-1)*b≤(a+b)^n :=
  scaledCommute (show Commute a b from mul_comm a b) ha Hsq Hsq' H n
end Partial
section Linear
variable {R:Type u} [s:Semiring R] [o:LinearOrder R]
local instance (priority:=4000) cleanPartial2 : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPre2 : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE2 : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT2 : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanAW2 : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast2 : NatCast R := cleanAW2.toNatCast
variable [IsOrderedRing R] [ExistsAddOfLE R] {a b:R}
theorem scaledLinear (Hcomm:Commute a b) (ha:0≤a)
    (H:0≤((2:Nat):R)*a+b) (n:Nat) : a^n+(n:R)*a^(n-1)*b≤(a+b)^n :=
  scaledCommute Hcomm ha (evenNonneg ⟨1,rfl⟩ b) (evenNonneg ⟨1,rfl⟩ (a+b)) H n
end Linear
section LinearComm
variable {R:Type u} [s:CommSemiring R] [o:LinearOrder R]
local instance (priority:=4000) cleanSemi3 : Semiring R := s.toSemiring
local instance (priority:=4000) cleanPartial3 : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPre3 : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE3 : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT3 : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanAW3 : AddMonoidWithOne R := cleanSemi3.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast3 : NatCast R := cleanAW3.toNatCast
variable [IsOrderedRing R] [ExistsAddOfLE R] {a b:R}
theorem scaledLinearComm (ha:0≤a)
    (H:0≤((2:Nat):R)*a+b) (n:Nat) : a^n+(n:R)*a^(n-1)*b≤(a+b)^n :=
  scaledLinear (show Commute a b from mul_comm a b) ha H n
end LinearComm
#print axioms Peanlib.CloudScaledBernoulli.scaledCommute
#print axioms scaledComm
#print axioms scaledLinear
#print axioms scaledLinearComm
end Peanlib.CloudScaledBernoulliCorollaries
