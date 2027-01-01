import CastMapPrimePort
import Mathlib.Algebra.IsPrimePow
namespace Peanlib.CloudPrimePowerGeneric
open Peanlib.CloudNatCastMapPrime
universe u
variable {M : Type u}
section Monoid
variable [Monoid M]
theorem addPow (a : M) (m n : Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun k=>a^(m+k)=a^m*a^k) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih;rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]
theorem mulPow (a : M) (m n : Nat) : a^(m*n)=(a^m)^n := by
  refine propagate (fun k=>a^(m*k)=(a^m)^k) ?_ ?_ n
  · rw [Nat.mul_zero,pow_zero,pow_zero]
  · intro k ih;rw [Nat.mul_succ,addPow,ih,pow_succ]
end Monoid
section WithZero
variable [CommMonoidWithZero M]
theorem primePowerSucc (n : M) : IsPrimePow n ↔ ∃ (p : M) (k : Nat), Prime p ∧ p^(k+1)=n := by
  constructor
  · intro h
    obtain ⟨p,k,hp,hk,e⟩:=h
    cases k with
    | zero =>exact False.elim (Nat.not_lt_zero _ hk)
    | succ k=>exact ⟨p,k,hp,e⟩
  · intro ⟨p,k,hp,e⟩
    exact ⟨p,k+1,hp,Nat.succ_pos _,e⟩
theorem primePowerPow {n : M} (hn : IsPrimePow n) {k : Nat} (hk : k≠0) : IsPrimePow (n^k) := by
  obtain ⟨p,j,hp,hj,e⟩:=hn
  have hk' : 0<k := Nat.pos_of_ne_zero hk
  refine ⟨p,j*k,hp,Nat.mul_pos hj hk',?_⟩
  exact (mulPow p j k).trans (congrArg (fun x=>x^k) e)
private theorem unitFactor {a b : M} (h : IsUnit (a*b)) : IsUnit a := by
  obtain ⟨u,hu⟩:=h
  refine ⟨⟨a,b*↑u⁻¹,?_,?_⟩,rfl⟩
  · rw [←mul_assoc,←hu]
    exact u.val_inv
  · rw [mul_comm (b*↑u⁻¹) a,←mul_assoc,←hu]
    exact u.val_inv
private theorem positivePowersNonunit {p:M} (hp:¬IsUnit p) (n:Nat) : ¬IsUnit (p^(n+1)) := by
  refine propagate (fun k=>¬IsUnit (p^(k+1))) ?_ ?_ n
  · rw [pow_one];exact hp
  · intro k ih h
    have hh : IsUnit (p^(k+1)*p) := by rw [←pow_succ];exact h
    exact ih (unitFactor hh)
theorem primePowerNotUnit {n : M} (h:IsPrimePow n) : ¬IsUnit n := by
  obtain ⟨p,k,hp,hk,e⟩:=h
  intro hunit
  cases k with
  | zero =>exact False.elim (Nat.not_lt_zero _ hk)
  | succ k =>
    exact positivePowersNonunit hp.not_isUnit k (e.symm ▸ hunit)
theorem unitNotPrimePower {n : M} (h:IsUnit n) : ¬IsPrimePow n := fun hn=>primePowerNotUnit hn h
theorem primePowerNotOne : ¬IsPrimePow (1:M) := unitNotPrimePower ⟨1,rfl⟩
theorem primePowerNeOne {n:M} (h:IsPrimePow n) : n≠1 := fun e=>primePowerNotOne (e ▸ h)
end WithZero
#print axioms mulPow
#print axioms primePowerSucc
#print axioms primePowerPow
#print axioms primePowerNotUnit
#print axioms unitNotPrimePower
#print axioms primePowerNotOne
#print axioms primePowerNeOne
end Peanlib.CloudPrimePowerGeneric
