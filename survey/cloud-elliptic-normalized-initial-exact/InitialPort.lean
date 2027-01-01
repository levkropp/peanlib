import SignedComplPort
namespace Peanlib.EDSInitial
open Peanlib.EDSRec
universe u
variable {R:Type u} [CommRing R]
local instance (priority:=10000) intEven : DecidablePred (fun n:Int=>Even n) := cleanIntDec
local instance (priority:=10000) natEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec
theorem preNatZero (b c d:R) : preNormCF b c d 0=0:=preZeroC b c d
theorem preIntZero (b c d:R) : preNormIntCF b c d (Int.ofNat 0)=0:=(prePosC b c d 0).trans (preZeroC b c d)
theorem preNatOne (b c d:R) : preNormCF b c d 1=1:=preOneC b c d
theorem preIntOne (b c d:R) : preNormIntCF b c d (Int.ofNat 1)=1:=(prePosC b c d 1).trans (preOneC b c d)
theorem preNatTwo (b c d:R) : preNormCF b c d 2=1:=preTwoC b c d
theorem preIntTwo (b c d:R) : preNormIntCF b c d (Int.ofNat 2)=1:=(prePosC b c d 2).trans (preTwoC b c d)
theorem preNatThree (b c d:R) : preNormCF b c d 3=c:=preThreeC b c d
theorem preIntThree (b c d:R) : preNormIntCF b c d (Int.ofNat 3)=c:=(prePosC b c d 3).trans (preThreeC b c d)
theorem preNatFour (b c d:R) : preNormCF b c d 4=d:=preFourC b c d
theorem preIntFour (b c d:R) : preNormIntCF b c d (Int.ofNat 4)=d:=(prePosC b c d 4).trans (preFourC b c d)
theorem preOfNat (b c d:R) (n:Nat) : preNormIntCF b c d (Int.ofNat n)=preNormCF b c d n := prePosC b c d n
theorem preNeg (b c d:R) (n:Int) : preNormIntCF b c d (Int.neg n)=rnegC (preNormIntCF b c d n) := preNegC b c d n
theorem normOfNat (b c d:R) (n:Nat) :
    normCF b c d (Int.ofNat n)=preNormCF (b^4) c d n * (if Even n then b else 1) := by
  unfold normCF
  rw [prePosC]
  by_cases h:Even n
  · rw [if_pos h,if_pos ((evenOfNatC n).mpr h)]
  · rw [if_neg h,if_neg (fun e=>h ((evenOfNatC n).mp e))]
theorem normZero (b c d:R) : normCF b c d (Int.ofNat 0)=0 := by
  rw [normOfNat,preNatZero]
  rw [if_pos (by exact ⟨0,rfl⟩ : Even (0:Nat))]
  exact zero_mul _
theorem normOne (b c d:R) : normCF b c d (Int.ofNat 1)=1 := by
  rw [normOfNat,preNatOne]
  rw [if_neg (by decide : ¬Even (1:Nat))]
  exact mul_one _
theorem normTwo (b c d:R) : normCF b c d (Int.ofNat 2)=b := by
  rw [normOfNat,preNatTwo]
  rw [if_pos (by exact ⟨1,rfl⟩ : Even (2:Nat))]
  exact one_mul _
theorem normThree (b c d:R) : normCF b c d (Int.ofNat 3)=c := by
  rw [normOfNat,preNatThree]
  rw [if_neg (by decide : ¬Even (3:Nat))]
  exact mul_one _
theorem normFour (b c d:R) : normCF b c d (Int.ofNat 4)=d*b := by
  rw [normOfNat,preNatFour]
  rw [if_pos (by exact ⟨2,rfl⟩ : Even (4:Nat))]
theorem complTwoZero (b c d:R) : complTwoCF b c d (Int.ofNat 0)=Nat.cast (2:Nat) := by
  unfold complTwoCF
  change (preNormIntCF (b^4) c d (Int.negSucc 0)^2 * preNormIntCF (b^4) c d (Int.ofNat 2) -
    preNormIntCF (b^4) c d (Int.negSucc 1) * preNormIntCF (b^4) c d (Int.ofNat 1)^2) * (if Even (Int.ofNat 0) then 1 else b)=Nat.cast (2:Nat)
  rw [if_pos (show Even (Int.ofNat 0) from ⟨0,rfl⟩),preNegSuccC,preNegSuccC,prePosC,prePosC]
  rw [preOneC,preTwoC,pow_succ,pow_one,negMulNegC,one_mul,one_mul,one_pow,mul_one,mul_one,sub_eq_add_neg]
  change (1:R)+rnegC (rnegC 1)=Nat.cast (2:Nat)
  rw [negNegC]
  exact (congrArg (fun x:R=>x+1) Nat.cast_one.symm).trans (Nat.cast_succ 1).symm
theorem complTwoOne (b c d:R) : complTwoCF b c d (Int.ofNat 1)=b := by
  unfold complTwoCF
  change (preNormIntCF (b^4) c d (Int.ofNat 0)^2 * preNormIntCF (b^4) c d (Int.ofNat 3) -
    preNormIntCF (b^4) c d (Int.negSucc 0) * preNormIntCF (b^4) c d (Int.ofNat 2)^2) * (if Even (Int.ofNat 1) then 1 else b)=b
  rw [if_neg (show ¬Even (Int.ofNat 1) by decide),prePosC,prePosC,prePosC,preNegSuccC]
  rw [preZeroC,preThreeC,preTwoC,preOneC,pow_succ,pow_one,mul_zero,zero_mul,one_pow,mul_one,zeroSubC,negNegC,one_mul]
theorem complTwoTwo (b c d:R) : complTwoCF b c d (Int.ofNat 2)=d := by
  unfold complTwoCF
  change (preNormIntCF (b^4) c d (Int.ofNat 1)^2 * preNormIntCF (b^4) c d (Int.ofNat 4) -
    preNormIntCF (b^4) c d (Int.ofNat 0) * preNormIntCF (b^4) c d (Int.ofNat 3)^2) * (if Even (Int.ofNat 2) then 1 else b)=d
  repeat rw [prePosC]
  rw [if_pos (show Even (Int.ofNat 2) from ⟨1,rfl⟩),preOneC,preFourC,preZeroC,preThreeC,one_pow,one_mul,zero_mul,subZeroC,mul_one]
theorem complTwoThree (b c d:R) :
    complTwoCF b c d (Int.ofNat 3)=preNormIntCF (b^4) c d (Int.ofNat 5)*b-d^2*b := by
  unfold complTwoCF
  change (preNormIntCF (b^4) c d (Int.ofNat 2)^2 * preNormIntCF (b^4) c d (Int.ofNat 5) -
    preNormIntCF (b^4) c d (Int.ofNat 1) * preNormIntCF (b^4) c d (Int.ofNat 4)^2) * (if Even (Int.ofNat 3) then 1 else b)=_
  rw [if_neg (show ¬Even (Int.ofNat 3) by decide),preIntTwo,preIntOne,preIntFour,one_pow,one_mul,one_mul,sub_mul]
theorem complTwoFour (b c d:R) :
    complTwoCF b c d (Int.ofNat 4)=c^2*preNormIntCF (b^4) c d (Int.ofNat 6)-preNormIntCF (b^4) c d (Int.ofNat 5)^2 := by
  unfold complTwoCF
  change (preNormIntCF (b^4) c d (Int.ofNat 3)^2 * preNormIntCF (b^4) c d (Int.ofNat 6) -
    preNormIntCF (b^4) c d (Int.ofNat 2) * preNormIntCF (b^4) c d (Int.ofNat 5)^2) * (if Even (Int.ofNat 4) then 1 else b)=_
  rw [if_pos (show Even (Int.ofNat 4) from ⟨2,rfl⟩),preIntThree,preIntTwo,one_mul,mul_one]
end Peanlib.EDSInitial
