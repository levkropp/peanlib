import BinomialGeneric
namespace Peanlib.BinomialGeneric
open Peanlib.Compare
universe u
variable {R : Type u} [inst : CommRing R]
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev rgrp : AddGroup R := AddGroupWithOne.toAddGroup (self:=Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst)))
abbrev rneg (a:R):R := @Neg.neg R ((Ring.toAddGroupWithOne (self:=CommRing.toRing (self:=inst))).toNeg) a
abbrev rsub (a b:R):R := @Sub.sub R (AddGroup.toSubNegMonoid (self:=rgrp)).toSub a b
theorem rnegAdd (a:R): rneg a+a=0 := @AddGroup.neg_add_cancel R rgrp a
theorem rnegEq {x y:R} (h:x+y=0) : x = rneg y :=
 calc
  x = x + 0 := (add_zero x).symm
  _ = x + (y + rneg y) := congrArg (fun z:R=>x+z) ((add_comm y (rneg y)).trans (rnegAdd y)).symm
  _ = (x+y)+ rneg y := (add_assoc x y (rneg y)).symm
  _ = 0 + rneg y := congrArg (fun z:R=>z + rneg y) h
  _ = rneg y := zero_add _
theorem rnegNeg (x:R) : rneg (rneg x)=x :=
 (rnegEq ((add_comm x (rneg x)).trans (rnegAdd x))).symm
theorem rmulNeg (x y:R) : x * rneg y = rneg (x*y) :=
 rnegEq (((mul_add x (rneg y) y).symm.trans (congrArg (fun t:R=>x*t) (rnegAdd y))).trans (mul_zero x))
theorem rnegMul (x y:R) : rneg x * y = rneg (x*y) :=
 (mul_comm _ _).trans ((rmulNeg y x).trans (congrArg rneg (mul_comm _ _)))
theorem rnegMulNeg (x y:R) : rneg x * rneg y = x*y :=
 (rmulNeg (rneg x) y).trans ((congrArg rneg (rnegMul x y)).trans (rnegNeg _))
theorem rsubEq (x y:R) : rsub x y = x+rneg y :=
 @SubNegMonoid.sub_eq_add_neg R (AddGroup.toSubNegMonoid (self:=rgrp)) x y

theorem powProduct (a b : R) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,ih]
    calc
      _ = a^n*(b^n*(a*b)) := mul_assoc _ _ _
      _ = a^n*((b^n*a)*b) := congrArg (_*·) (mul_assoc _ _ _).symm
      _ = a^n*((a*b^n)*b) := congrArg (fun z=>_*(z*b)) (mul_comm _ _)
      _ = a^n*(a*(b^n*b)) := congrArg (_*·) (mul_assoc _ _ _)
      _ = _ := (mul_assoc _ _ _).symm

theorem negPowClean (a : R) (n : Nat) : (rneg a)^n=(rneg (1:R))^n*a^n := by
  have h : rneg (1:R)*a = rneg a := (rnegMul _ _).trans (congrArg rneg (one_mul _))
  exact (congrArg (·^n) h).symm.trans (powProduct (rneg 1) a n)
theorem signStep (n : Nat) : (rneg (1:R))^(n+2)=(rneg (1:R))^n := by
  rw [pow_succ,pow_succ,mul_assoc]
  have h : (rneg (1:R))*(rneg 1)=1 := (rnegMulNeg _ _).trans (mul_one _)
  rw [h,mul_one]
theorem signIndex (n m : Nat) (h : m≤n) :
    (rneg (1:R))^(n-m)=(rneg (1:R))^(m+n) := by
  induction m generalizing n with
  | zero => rw [Nat.sub_zero,Nat.zero_add]
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      rw [Nat.succ_sub_succ,Nat.succ_add,Nat.add_succ,signStep]
      exact ih n (Nat.le_of_succ_le_succ h)
def signedBinTerm (x y : R) (n m : Nat) : R :=
    (rneg (1:R))^(m+n)*x^m*y^(n-m)*(chooseNat n m:R)

theorem subBinomial (x y : R) (n : Nat) :
    (rsub x y)^n = sumRange (signedBinTerm x y n) (n+1) := by
  rw [rsubEq,binomial]
  apply sumCongr
  intro i hi
  unfold binTerm signedBinTerm
  rw [negPowClean,signIndex n i (Nat.le_of_lt_succ hi)]
  apply congrArg (·*(chooseNat n i:R))
  calc
    _ = (x^i*(rneg (1:R))^(i+n))*y^(n-i) := (mul_assoc _ _ _).symm
    _ = _ := congrArg (·*y^(n-i)) (mul_comm _ _)

end Peanlib.BinomialGeneric
#print axioms Peanlib.BinomialGeneric.subBinomial
#print axioms Peanlib.BinomialGeneric.negPowClean
#print axioms Peanlib.BinomialGeneric.signStep
#print axioms Peanlib.BinomialGeneric.signIndex
