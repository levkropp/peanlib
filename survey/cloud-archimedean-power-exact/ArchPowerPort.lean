import BernoulliPort
import Mathlib.Algebra.Order.Archimedean.Basic
set_option linter.unusedSectionVars false
namespace Peanlib.CloudArchPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudBernoulli Peanlib.CloudPowerSign
universe u
variable {R:Type u} [s:Semiring R] [o:LinearOrder R]
local instance (priority:=4000) cleanPartial : PartialOrder R := o.toPartialOrder
local instance (priority:=4000) cleanPre : Preorder R := o.toPartialOrder.toPreorder
local instance (priority:=4000) cleanLE : LE R := o.toPartialOrder.toPreorder.toLE
local instance (priority:=4000) cleanLT : LT R := o.toPartialOrder.toPreorder.toLT
local instance (priority:=4000) cleanAW : AddMonoidWithOne R := s.toNonAssocSemiring.toAddCommMonoidWithOne.toAddMonoidWithOne
local instance (priority:=4000) cleanNatCast : NatCast R := cleanAW.toNatCast
variable [r:IsStrictOrderedRing R] [Archimedean R] [ExistsAddOfLE R]
local instance (priority:=4000) cleanOR : IsOrderedRing R := Peanlib.CloudPowerSign.cleanOrdered
local instance (priority:=4000) cleanRightStrict : AddRightStrictMono R := Peanlib.CloudPowerSign.cleanRightStrict
local instance (priority:=4000) cleanRightReflect : AddRightReflectLT R := Peanlib.CloudPowerSign.cleanRightReflect
local instance (priority:=4000) cleanOneNZ : NeZero (1:R) := ⟨by
  intro e
  obtain ⟨a,b,h⟩:=r.toNontrivial.exists_pair_ne
  have zeroAll (x:R):x=0:=by
    calc x=x*1:=(mul_one x).symm
      _=x*0:=congrArg (fun z:R=>x*z) e
      _=0:=mul_zero x
  exact h ((zeroAll a).trans (zeroAll b).symm)⟩
private theorem nsmulCast (n:Nat) (a:R) : n • a = (n:R)*a := by
  refine propagate (fun n=> n • a = (n:R)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih
    rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
private theorem castNonneg (n:Nat):0≤(n:R) := by
  refine propagate (fun n=>0≤(n:R)) ?_ ?_ n
  · rw [Nat.cast_zero]
  · intro k ih
    rw [Nat.cast_succ]
    exact add_nonneg ih r.toZeroLEOneClass.zero_le_one
private theorem posUnbounded (x a:R) (ha:0<a) : ∃ n:Nat, x < (a+1)^n := by
  obtain ⟨n,h⟩:=Archimedean.arch x ha
  refine ⟨n,?_⟩
  rw [nsmulCast] at h
  have hz:0≤(1:R)+a:=add_nonneg r.toZeroLEOneClass.zero_le_one ha.le
  have h2:0≤((2:Nat):R)+a:=add_nonneg (castNonneg 2) ha.le
  have hb:=bernoulliAux (evenNonneg ⟨1,rfl⟩ a) (evenNonneg ⟨1,rfl⟩ (1+a)) h2 n
  have hstep : (n:R)*a < 1+(n:R)*a := by
    have h1: (0:R)<1 := zero_lt_one
    have h := add_lt_add_right h1 ((n:R)*a)
    rw [add_zero,add_comm ((n:R)*a) 1] at h
    exact h
  rw [add_comm a 1]
  exact lt_of_lt_of_le (lt_of_le_of_lt h hstep) hb
private theorem unbounded (x:R) {y:R} (hy:1<y) : ∃ n:Nat,x<y^n := by
  obtain ⟨z,hz,e⟩ := exists_pos_add_of_lt' hy
  rw [←e,add_comm 1 z]
  exact posUnbounded x z hz

theorem powNear {x y:R} (hx:1≤x) (hy:1<y) : ∃ n:Nat,y^n≤x ∧ x<y^(n+1) := by
  obtain ⟨k,hk⟩:=unbounded x hy
  have h : ∀ n:Nat, (y^n≤x) ∨ ∃ j:Nat,y^j≤x ∧ x<y^(j+1) := by
    intro n
    refine propagate (fun n=> (y^n≤x) ∨ ∃ j:Nat,y^j≤x ∧ x<y^(j+1)) ?_ ?_ n
    · left; rw [pow_zero]; exact hx
    · intro i ih
      cases ih with
      | inr h=>exact Or.inr h
      | inl h=>cases le_or_gt (y^(i+1)) x with
        | inl h' => exact Or.inl h'
        | inr h' => exact Or.inr ⟨i,h,h'⟩
  cases h k with
  | inl h=>exact False.elim (not_le_of_gt hk h)
  | inr h=>exact h
end Peanlib.CloudArchPower
