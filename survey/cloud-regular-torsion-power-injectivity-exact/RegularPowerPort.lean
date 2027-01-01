import GroupPowerPort
import Mathlib.Algebra.Ring.NonZeroDivisors
namespace Peanlib.CloudRegularPower
open Peanlib.CloudNatCastMapPrime Peanlib.CloudGroupPower
universe u
variable {R:Type u}
section Monoid
variable [Monoid R] {r:R}
private theorem powLeft (h:IsLeftRegular r) (n:Nat) : ∀ a b:R,r^n*a=r^n*b→a=b := by
  refine propagate (fun n=>∀ a b:R,r^n*a=r^n*b→a=b) ?_ ?_ n
  · intro a b e;rw [pow_zero,one_mul,one_mul] at e;exact e
  · intro k ih a b e
    rw [leftSucc,mul_assoc,mul_assoc] at e
    exact ih a b (h e)
private theorem powRight (h:IsRightRegular r) (n:Nat) : ∀ a b:R,a*r^n=b*r^n→a=b := by
  refine propagate (fun n=>∀ a b:R,a*r^n=b*r^n→a=b) ?_ ?_ n
  · intro a b e;rw [pow_zero,mul_one,mul_one] at e;exact e
  · intro k ih a b e
    rw [pow_succ,←mul_assoc,←mul_assoc] at e;exact ih a b (h e)
private theorem expZero [IsMulTorsionFree R] (hne:r≠1) {n:Nat} (e:r^n=1) : n=0 := by
  cases n with
  | zero=>rfl
  | succ k=>exact False.elim (hne (IsMulTorsionFree.pow_left_injective (fun h=>Nat.noConfusion h) (e.trans (onePower (k+1)).symm)))
private theorem leftOrdered [IsMulTorsionFree R] (h:IsLeftRegular r) (hne:r≠1) {n m:Nat} (le:n≤m) (e:r^n=r^m):n=m := by
  obtain ⟨d,hd⟩:=Nat.le.dest le
  have e':r^n*1=r^n*r^d:=by rw [mul_one,←addPower,hd];exact e
  have d0:=expZero hne (powLeft h n 1 (r^d) e').symm
  rw [←hd,d0,Nat.add_zero]
private theorem rightOrdered [IsMulTorsionFree R] (h:IsRightRegular r) (hne:r≠1) {n m:Nat} (le:n≤m) (e:r^n=r^m):n=m := by
  obtain ⟨d,hd⟩:=Nat.le.dest le
  have e':1*r^n=r^d*r^n:=by rw [one_mul,←addPower,Nat.add_comm d n,hd];exact e
  have d0:=expZero hne (powRight h n 1 (r^d) e').symm
  rw [←hd,d0,Nat.add_zero]
theorem leftInj [IsMulTorsionFree R] (hx:IsLeftRegular r) (hx':r≠1): Function.Injective (fun n:Nat=>r^n) := by
  intro n m e
  cases Nat.le_total n m with
  | inl le=>exact leftOrdered hx hx' le e
  | inr le=>exact (leftOrdered hx hx' le e.symm).symm
end Monoid
theorem rightInj {M:Type u} [Monoid M] [IsMulTorsionFree M] {x:M}
    (hx:IsRightRegular x) (hx':x≠1): Function.Injective (fun n:Nat=>x^n) := by
  intro n m e
  cases Nat.le_total n m with
  | inl le=>exact rightOrdered hx hx' le e
  | inr le=>exact (rightOrdered hx hx' le e.symm).symm
section Cancel
variable {M:Type u} [g:CancelMonoid M] [IsMulTorsionFree M]
theorem cancelInj {x:M} (hx:x≠1):Function.Injective (fun n:Nat=>x^n) := leftInj (fun _ _ h=>mul_left_cancel h) hx
theorem cancelIff {x:M} (hx:x≠1) {n m:Nat}:x^n=x^m↔n=m :=
  ⟨fun h=>cancelInj hx h,fun e=>congrArg (x^·) e⟩
end Cancel
section CancelZero
variable {M:Type u} [g:MonoidWithZero M] [IsLeftCancelMulZero M] [IsMulTorsionFree M]
local instance (priority:=4000) cleanM : Monoid M := g.toMonoid
theorem cancelZeroInj {x:M} (hx:x≠1) (hx':x≠0):Function.Injective (fun n:Nat=>x^n) :=
  leftInj (fun _ _ h=>IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hx' h) hx
theorem cancelZeroIff {x:M} (hx:x≠1) (hx':x≠0) {n m:Nat}:x^n=x^m↔n=m :=
  ⟨fun h=>cancelZeroInj hx hx' h,fun e=>congrArg (x^·) e⟩
end CancelZero
section Add
variable [AddMonoid R] {r:R}
private theorem nsmulAddCF (r:R)(m n:Nat):(m+n)•r=m•r+n•r := by
  refine propagate (fun n=>(m+n)•r=m•r+n•r) ?_ ?_ n
  · rw [Nat.add_zero,zero_nsmul,add_zero]
  · intro k ih;rw [Nat.add_succ,succ_nsmul,succ_nsmul,ih,add_assoc]
private theorem nsmulLeftCF (r:R)(n:Nat):(n+1)•r=r+n•r := by
  have e:(n+1)•r=(1+n)•r:=congrArg (fun k:Nat=>k•r) (Nat.add_comm n 1)
  exact e.trans ((nsmulAddCF r 1 n).trans (congrArg (·+n•r) (one_nsmul r)))
private theorem scalarLeft (h:IsAddLeftRegular r) (n:Nat) : ∀ a b:R,n•r+a=n•r+b→a=b := by
  refine propagate (fun n=>∀ a b:R,n•r+a=n•r+b→a=b) ?_ ?_ n
  · intro a b e;rw [zero_nsmul,zero_add,zero_add] at e;exact e
  · intro k ih a b e
    rw [nsmulLeftCF,add_assoc,add_assoc] at e;exact ih a b (h e)
private theorem scalarRight (h:IsAddRightRegular r) (n:Nat) : ∀ a b:R,a+n•r=b+n•r→a=b := by
  refine propagate (fun n=>∀ a b:R,a+n•r=b+n•r→a=b) ?_ ?_ n
  · intro a b e;rw [zero_nsmul,add_zero,add_zero] at e;exact e
  · intro k ih a b e
    rw [succ_nsmul,←add_assoc,←add_assoc] at e;exact ih a b (h e)
private theorem zeroScalar (n:Nat) : n•(0:R)=0 := by
  refine propagate (fun n=>n•(0:R)=0) ?_ ?_ n
  · rw [zero_nsmul]
  · intro k ih;rw [succ_nsmul,ih,add_zero]
private theorem scalarZero [IsAddTorsionFree R] (hne:r≠0) {n:Nat} (e:n•r=0) : n=0 := by
  cases n with
  | zero=>rfl
  | succ k=>exact False.elim (hne (IsAddTorsionFree.nsmul_right_injective (fun h=>Nat.noConfusion h) (e.trans (zeroScalar (R:=R) (k+1)).symm)))
private theorem scalarLeftOrdered [IsAddTorsionFree R] (h:IsAddLeftRegular r) (hne:r≠0) {n m:Nat} (le:n≤m) (e:n•r=m•r):n=m := by
  obtain ⟨d,hd⟩:=Nat.le.dest le
  have e':n•r+0=n•r+d•r:=by rw [add_zero,←nsmulAddCF,hd];exact e
  have d0:=scalarZero hne (scalarLeft h n 0 (d•r) e').symm
  rw [←hd,d0,Nat.add_zero]
private theorem scalarRightOrdered [IsAddTorsionFree R] (h:IsAddRightRegular r) (hne:r≠0) {n m:Nat} (le:n≤m) (e:n•r=m•r):n=m := by
  obtain ⟨d,hd⟩:=Nat.le.dest le
  have e':0+n•r=d•r+n•r:=by rw [zero_add,←nsmulAddCF,Nat.add_comm d n,hd];exact e
  have d0:=scalarZero hne (scalarRight h n 0 (d•r) e').symm
  rw [←hd,d0,Nat.add_zero]
theorem addLeftInj [IsAddTorsionFree R] (hx:IsAddLeftRegular r) (hx':r≠0):Function.Injective (fun n:Nat=>n•r) := by
  intro n m e
  cases Nat.le_total n m with
  | inl le=>exact scalarLeftOrdered hx hx' le e
  | inr le=>exact (scalarLeftOrdered hx hx' le e.symm).symm
end Add
theorem addRightInj {M:Type u} [AddMonoid M] [IsAddTorsionFree M] {x:M}
    (hx:IsAddRightRegular x) (hx':x≠0):Function.Injective (fun n:Nat=>n•x) := by
  intro n m e
  cases Nat.le_total n m with
  | inl le=>exact scalarRightOrdered hx hx' le e
  | inr le=>exact (scalarRightOrdered hx hx' le e.symm).symm
end Peanlib.CloudRegularPower
