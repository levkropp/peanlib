import CastMapPrimePort
import Mathlib.Data.Nat.Factorial.NatCast
namespace Peanlib.CloudFactUnit
open Peanlib.CloudNatCastMapPrime
universe u
variable {A:Type u}
private theorem castAddCF [AddMonoidWithOne A] (m n:Nat) : ((m+n:Nat):A)=(m:A)+n := by
  refine propagate (fun k=>((m+k:Nat):A)=(m:A)+k) ?_ ?_ n
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k ih;rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
private theorem castMulCF [NonAssocSemiring A] (m n:Nat) : ((m*n:Nat):A)=(m:A)*n := by
  refine propagate (fun k=>((m*k:Nat):A)=(m:A)*k) ?_ ?_ n
  · rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  · intro k ih;rw [Nat.mul_succ,castAddCF,ih,Nat.cast_succ,mul_add,mul_one]
private theorem unitRight [Monoid A] {a b:A} (hc:a*b=b*a) (hab:IsUnit (a*b)) : IsUnit b := by
  obtain ⟨u,hu⟩:=hab
  have hl:(u.inv*a)*b=1 := by rw [mul_assoc,←hu];exact u.inv_val
  have hr:b*(a*u.inv)=1 := by rw [←mul_assoc,←hc,←hu];exact u.val_inv
  have e:u.inv*a=a*u.inv := calc
    _ = (u.inv*a)*1 := (mul_one _).symm
    _ = (u.inv*a)*(b*(a*u.inv)) := congrArg (fun z=> (u.inv*a)*z) hr.symm
    _ = ((u.inv*a)*b)*(a*u.inv) := (mul_assoc _ _ _).symm
    _ = a*u.inv := by rw [hl,one_mul]
  exact ⟨⟨b,a*u.inv,hr,e ▸ hl⟩,rfl⟩
private theorem step [Semiring A] (n:Nat) (h:IsUnit (Nat.factorial (n+1):A)) : IsUnit (Nat.factorial n:A) := by
  rw [Nat.factorial_succ,castMulCF] at h
  exact unitRight ((castMulCF (A:=A) (n+1) (Nat.factorial n)).symm.trans
    ((congrArg (fun z:Nat=>(z:A)) (Nat.mul_comm _ _)).trans (castMulCF _ _))) h
theorem factorialLE [Semiring A] {n:Nat} (hn:IsUnit (Nat.factorial n:A)) {m:Nat} (hm:m≤n) :
    IsUnit (Nat.factorial m:A) := by
  have h:∀ b:Nat, IsUnit (Nat.factorial b:A)→∀ m≤b,IsUnit (Nat.factorial m:A) := by
    refine propagate (fun b=>IsUnit (Nat.factorial b:A)→∀ m≤b,IsUnit (Nat.factorial m:A)) ?_ ?_
    · intro h m hm;have e:=Nat.le_antisymm hm (Nat.zero_le m);exact e.symm ▸ h
    · intro b ih hu m hm
      cases Nat.lt_or_ge m (b+1) with
      | inl lt=>exact ih (step b hu) m (Nat.le_of_lt_succ lt)
      | inr ge=>exact (Nat.le_antisymm hm ge).symm ▸ hu
  exact h n hn m hm
theorem factorialLT [Semiring A] {n:Nat} (hn:IsUnit (Nat.factorial (n-1):A)) {m:Nat} (hm:m<n) :
    IsUnit (Nat.factorial m:A) := factorialLE hn (Nat.le_sub_one_of_lt hm)
end Peanlib.CloudFactUnit
#print axioms Peanlib.CloudFactUnit.factorialLE
#print axioms Peanlib.CloudFactUnit.factorialLT
