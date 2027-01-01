import CastMapPrimePort
import Mathlib.Algebra.Ring.Commute
namespace Peanlib.CloudSignPower
open Peanlib.CloudNatCastMapPrime
universe u
set_option linter.unusedSectionVars false
private theorem subAdd : ∀ a b:Nat,a≤b→b-a+a=b
  | 0,b,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd a b (Nat.le_of_succ_le_succ h)]
private theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans ((Nat.add_comm _ _).trans (subAdd _ _ h))
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
private theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
private theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
private theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)

section Neg
variable (R:Type u) [Monoid R] [HasDistribNeg R]
theorem signOr (n:Nat) : (-1:R)^n=1∨(-1:R)^n= -1 := by
  refine propagate (fun k=>(-1:R)^k=1∨(-1:R)^k= -1) (Or.inl (pow_zero _)) ?_ n
  intro k h
  cases h with
  | inl e=>right;rw [pow_succ,e,one_mul]
  | inr e=>left;rw [pow_succ,e,HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,mul_one,InvolutiveNeg.neg_neg]
variable {R}
theorem negPower (a:R) (n:Nat) : (-a)^n=(-1)^n*a^n := by
  refine propagate (fun k=>(-a)^k=(-1)^k*a^k) ?_ ?_ n
  · rw [pow_zero,pow_zero,pow_zero,one_mul]
  · intro k ih
    rw [pow_succ,ih,pow_succ,pow_succ]
    calc
      ((-1:R)^k*a^k)*(-a) = -(((-1:R)^k*a^k)*a) := HasDistribNeg.mul_neg _ _
      _ = -((-1:R)^k*(a^k*a)) := congrArg Neg.neg (mul_assoc _ _ _)
      _ = ((-1:R)^k*(-1))*(a^k*a) := by rw [HasDistribNeg.mul_neg,mul_one,HasDistribNeg.neg_mul]
theorem negPowerRight (a:R) (n:Nat) : (-a)^n=a^n*(-1)^n := by
  rw [negPower]
  cases signOr R n with
  | inl e=>rw [e,one_mul,mul_one]
  | inr e=>rw [e,HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,one_mul,mul_one]
private theorem signSquare : (-1:R)*(-1:R)=1 := by rw [HasDistribNeg.neg_mul,HasDistribNeg.mul_neg,mul_one,InvolutiveNeg.neg_neg]
private theorem signDouble (n:Nat) : (-1:R)^(2*n)=1 := by
  refine propagate (fun k=>(-1:R)^(2*k)=1) ?_ ?_ n
  · rw [Nat.mul_zero,pow_zero]
  · intro k ih
    rw [Nat.mul_succ]
    change (-1:R)^(2*k+1+1)=1
    rw [pow_succ,pow_succ,ih,one_mul,signSquare]
private theorem addPow (a:R) (m n:Nat) : a^(m+n)=a^m*a^n := by
  refine propagate (fun k=>a^(m+k)=a^m*a^k) ?_ ?_ n
  · rw [Nat.add_zero,pow_zero,mul_one]
  · intro k ih;rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]
private theorem signModCF (n:Nat) : (-1:R)^n=(-1)^ (n%2) := by
  have e:=fmSplitNat (m:=2) (Nat.succ_pos 1) n
  conv_lhs=>rw [←e]
  rw [addPow,signDouble,one_mul]
end Neg
section Ring
variable {R:Type u} [r:Ring R]
local instance (priority:=4000) cleanNeg : Neg R := r.toAddCommGroup.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) cleanZero : Zero R := r.toAddGroupWithOne.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
private theorem negZeroCF : -(0:R)=0 := by
  have h:=r.toAddCommGroup.toAddGroup.neg_add_cancel (0:R)
  rw [add_zero] at h
  exact h
private theorem negIsZero (a:R): -a=0↔a=0 :=
  ⟨fun e=>((r.toAddCommGroup.toAddGroup.toSubtractionMonoid.toInvolutiveNeg.neg_neg a).symm.trans (congrArg Neg.neg e)).trans negZeroCF,fun e=>e.symm ▸ negZeroCF⟩
theorem signLeftZero {a:R} {n:Nat} : (-1)^n*a=0↔a=0 := by
  cases signOr R n with
  | inl e=>rw [e,one_mul]
  | inr e=>rw [e,neg_mul,one_mul];exact negIsZero a
theorem signRightZero {a:R} {n:Nat} : a*(-1)^n=0↔a=0 := by
  cases signOr R n with
  | inl e=>rw [e,mul_one]
  | inr e=>rw [e,mul_neg,mul_one];exact negIsZero a
theorem signMod (n:Nat) : (-1:R)^n=(-1)^(n%2) := signModCF n
end Ring
#print axioms signOr
#print axioms negPower
#print axioms negPowerRight
#print axioms signLeftZero
#print axioms signRightZero
#print axioms signMod
end Peanlib.CloudSignPower
