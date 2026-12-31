import WordPort
import Mathlib.Algebra.Order.Ring.Basic
namespace Peanlib.CloudPowerBounds
open Peanlib.CloudNatCastMapPrime
universe u
variable {R:Type u} [s:Semiring R] [o:PartialOrder R]
local instance (priority:=4000) cleanPre : Preorder R := o.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [r:IsOrderedRing R] {a b x y:R} {n:Nat}
private theorem powComm (a:R) (n:Nat):a*a^n=a^n*a := by
  refine propagate (fun n=>a*a^n=a^n*a) ?_ ?_ n
  · rw [pow_zero,mul_one,one_mul]
  · intro k h;rw [pow_succ,←mul_assoc,h,mul_assoc]
private theorem powLeft (a:R) (n:Nat):a^(n+1)=a*a^n := (pow_succ a n).trans (powComm a n).symm
private theorem powNonneg (ha:0≤a) (n:Nat):0≤a^n := by
  refine propagate (fun k=>0≤a^k) ?_ ?_ n
  · rw [pow_zero];exact r.toZeroLEOneClass.zero_le_one
  · intro k ih;rw [pow_succ];exact mul_nonneg ih ha
private theorem powMono {a b:R} (ha:0≤a) (h:a≤b) (n:Nat):a^n≤b^n := by
  refine propagate (fun k=>a^k≤b^k) ?_ ?_ n
  · rw [pow_zero,pow_zero]
  · intro k ih
    rw [pow_succ a k,pow_succ b k]
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left h (powNonneg (le_trans ha h) k))
theorem powSumLe (hx:0≤x) (hy:0≤y) (hn:n≠0) : x^n+y^n≤(x+y)^n := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
  refine propagate (fun k=>x^(k+1)+y^(k+1)≤(x+y)^(k+1)) ?_ ?_ k
  · rw [pow_one,pow_one,pow_one]
  · intro k ih
    have h1:0≤x*y^(k+1)+y*x^(k+1):=add_nonneg (mul_nonneg hx (powNonneg hy _)) (mul_nonneg hy (powNonneg hx _))
    have h2:0≤x+y:=add_nonneg hx hy
    calc
      _=x*x^(k+1)+y*y^(k+1):=by rw [powLeft x (k+1),powLeft y (k+1)]
      _≤x*x^(k+1)+y*y^(k+1)+(x*y^(k+1)+y*x^(k+1)):=le_add_of_nonneg_right h1
      _=(x+y)*(x^(k+1)+y^(k+1)):=by
        rw [add_mul,mul_add,mul_add,add_comm (y*x^(k+1)),←add_assoc,←add_assoc,add_assoc (x*x^(k+1)) (x*y^(k+1)),add_comm (x*y^(k+1)) (y*y^(k+1)),←add_assoc]
      _≤(x+y)*(x+y)^(k+1):=mul_le_mul_of_nonneg_left ih h2
      _=(x+y)^((k+1)+1):=(powLeft _ _).symm
theorem powSumLeTwo (ha:0≤a) (hb:0≤b) : a^n+b^n≤((2:Nat):R)*(a+b)^n := by
  have h1:a≤a+b:=le_add_of_nonneg_right hb
  have h2:b≤a+b:=by
    have q:=r.toIsOrderedAddMonoid.add_le_add_left 0 a ha b
    rw [zero_add] at q;exact q
  have h : a^n+b^n≤(a+b)^n+(a+b)^n :=
    le_trans (r.toIsOrderedAddMonoid.add_le_add_left _ _ (powMono ha h1 n) (b^n))
      (r.toIsOrderedAddMonoid.add_le_add_right _ _ (powMono hb h2 n) ((a+b)^n))
  have e : ((2:Nat):R)=1+1 := by
    change ((2:Nat):R)=1+1
    rw [Nat.cast_succ,Nat.cast_one]
  rw [e,add_mul,one_mul]
  exact h
end Peanlib.CloudPowerBounds
