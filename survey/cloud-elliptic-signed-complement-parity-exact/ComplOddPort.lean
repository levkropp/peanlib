import ComplEvenPort
namespace Peanlib.EDSRec
open Peanlib.Compare
local instance (priority:=10000) complOddEven : DecidablePred (fun n:Int=>Even n) := cleanIntDec
variable {R:Type u} [CommRing R]
private theorem sqD (x:R):x^2=x*x := by rw [pow_succ,pow_one]
private theorem negSqD (x:R):(rnegC x)^2=x^2 := by rw [sqD,sqD,negMulNegC]
private theorem normOneC (b c d:R):normCF b c d 1=1 := by
  unfold normCF
  have e:¬Even (1:Int):=fun he=> notEvenOddPA 0 ((evenOfNatC 1).mp he)
  rw [if_neg e]
  change preNormIntCF (b^4) c d (Int.ofNat 1)*1=1
  rw [prePosC,preOneC,mul_one]
private theorem complOddPosC (b c d:R)(k:Int)(m:Nat):
  complIntCF b c d k (2*Int.ofNat m+1) =
    complIntCF b c d k (Int.ofNat m)^2*normCF b c d ((Int.ofNat m+1)*k+1)*normCF b c d ((Int.ofNat m+1)*k-1) -
      complIntCF b c d k (Int.ofNat m+1)^2*normCF b c d (Int.ofNat m*k+1)*normCF b c d (Int.ofNat m*k-1) := by
  cases m with
  | zero =>
    change complIntCF b c d k (Int.ofNat 1) =
      complIntCF b c d k (Int.ofNat 0)^2*normCF b c d ((Int.ofNat 0+1)*k+1)*normCF b c d ((Int.ofNat 0+1)*k-1) -
      complIntCF b c d k (Int.ofNat 1)^2*normCF b c d (0*k+1)*normCF b c d (0*k-1)
    have h0: (0:Int)*k=0 := by
      cases k with
      | ofNat n => change Int.ofNat (0*n)=0;rw [Nat.zero_mul];rfl
      | negSucc n => change Int.neg (Int.ofNat (0*(n+1)))=0;rw [Nat.zero_mul];rfl
    rw [h0]
    change complIntCF b c d k (Int.ofNat 1) =
      complIntCF b c d k (Int.ofNat 0)^2*normCF b c d ((Int.ofNat 0+1)*k+1)*normCF b c d ((Int.ofNat 0+1)*k-1) -
      complIntCF b c d k (Int.ofNat 1)^2*normCF b c d 1*normCF b c d (Int.neg 1)
    repeat rw [complPosC]
    rw [complZeroC,complOneC,exactNormNeg,normOneC,sqD,sqD]
    repeat first | rw [mul_zero] | rw [zero_mul] | rw [one_mul] | rw [mul_one]
    rw [zeroSubC,negNegC]
  | succ m =>
    change complIntCF b c d k (Int.ofNat (2*(m+1)+1)) =
      complIntCF b c d k (Int.ofNat (m+1))^2*normCF b c d ((Int.ofNat (m+2))*k+1)*normCF b c d ((Int.ofNat (m+2))*k-1) -
      complIntCF b c d k (Int.ofNat (m+2))^2*normCF b c d (Int.ofNat (m+1)*k+1)*normCF b c d (Int.ofNat (m+1)*k-1)
    repeat rw [complPosC]
    rw [exactComplOdd]
    rfl
private theorem negComplProd (a x y:R):a*rnegC x*rnegC y=a*y*x := by
  rw [mulNegC a x,negMulNegC,mul_assoc,mul_comm x y,←mul_assoc]
private theorem negSuccPlusOneC (m:Nat):Int.negSucc m+1=Int.neg (Int.ofNat m) := by cases m <;> rfl
theorem exactComplOddSigned (b c d:R)(k z:Int):
  complIntCF b c d k (2*z+1) =
    complIntCF b c d k z^2*normCF b c d ((z+1)*k+1)*normCF b c d ((z+1)*k-1) -
      complIntCF b c d k (z+1)^2*normCF b c d (z*k+1)*normCF b c d (z*k-1) := by
  cases z with
  | ofNat m => exact complOddPosC b c d k m
  | negSucc m =>
    rw [negSuccPlusOneC]
    change complIntCF b c d k (Int.neg (Int.ofNat (2*m+1))) =
      complIntCF b c d k (Int.neg (Int.ofNat (m+1)))^2*normCF b c d (Int.neg (Int.ofNat m)*k+1)*normCF b c d (Int.neg (Int.ofNat m)*k-1) -
      complIntCF b c d k (Int.neg (Int.ofNat m))^2*normCF b c d (Int.neg (Int.ofNat (m+1))*k+1)*normCF b c d (Int.neg (Int.ofNat (m+1))*k-1)
    repeat rw [intNegMulC]
    repeat rw [posOneShift]
    repeat rw [negOneShift]
    repeat rw [complNegC]
    repeat rw [exactNormNeg]
    repeat rw [negSqD]
    repeat rw [negComplProd]
    have hp:=complOddPosC b c d k m
    change complIntCF b c d k (Int.ofNat (2*m+1)) =
      complIntCF b c d k (Int.ofNat m)^2*normCF b c d ((Int.ofNat (m+1))*k+1)*normCF b c d ((Int.ofNat (m+1))*k-1) -
      complIntCF b c d k (Int.ofNat (m+1))^2*normCF b c d (Int.ofNat m*k+1)*normCF b c d (Int.ofNat m*k-1) at hp
    rw [hp,negSubC]
#print axioms normOneC
#print axioms complOddPosC
#print axioms negComplProd
#print axioms negSuccPlusOneC
#print axioms exactComplOddSigned
end Peanlib.EDSRec
