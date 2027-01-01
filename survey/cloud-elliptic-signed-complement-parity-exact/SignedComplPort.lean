import NormParityPort
import MapComplPort
namespace Peanlib.EDSRec
open Peanlib.Compare
local instance (priority:=10000) signedComplEven : DecidablePred (fun n:Int=>Even n) := cleanIntDec
variable {R:Type u} [CommRing R]
private theorem castZC' : (IntCast.intCast (Int.ofNat 0):R)=0 := (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero
private theorem castMC' : (IntCast.intCast (Int.negSucc 0):R)=rnegC (1:R) :=
  (AddGroupWithOne.intCast_negSucc 0).trans (congrArg rnegC Nat.cast_one)
theorem complZeroC (b c d:R)(k:Int):complRecCF b c d k 0=0 := (complFixStep b c d k 0).trans rfl
theorem complOneC (b c d:R)(k:Int):complRecCF b c d k 1=1 := (complFixStep b c d k 1).trans rfl
theorem complPosC (b c d:R)(k:Int)(n:Nat):complIntCF b c d k (Int.ofNat n)=complRecCF b c d k n := by
  cases n with
  | zero =>
    change (IntCast.intCast (Int.ofNat 0):R)*complRecCF b c d k 0=complRecCF b c d k 0
    rw [castZC',complZeroC,zero_mul]
  | succ n =>
    change ((1:Int):R)*complRecCF b c d k n.succ=complRecCF b c d k n.succ
    rw [Int.cast_one,one_mul]
theorem complNegSuccC (b c d:R)(k:Int)(n:Nat):complIntCF b c d k (Int.negSucc n)=rnegC (complRecCF b c d k (n+1)) := by
  change (IntCast.intCast (Int.negSucc 0):R)*complRecCF b c d k (n+1)=rnegC (complRecCF b c d k (n+1))
  rw [castMC',negMulC,one_mul]
theorem complNegC (b c d:R)(k z:Int):complIntCF b c d k (Int.neg z)=rnegC (complIntCF b c d k z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => change complIntCF b c d k (Int.ofNat 0)=rnegC (complIntCF b c d k (Int.ofNat 0));rw [complPosC,complZeroC,negZeroC]
    | succ n => change complIntCF b c d k (Int.negSucc n)=rnegC (complIntCF b c d k (Int.ofNat n.succ));rw [complNegSuccC,complPosC]
  | negSucc n =>
    change complIntCF b c d k (Int.ofNat n.succ)=rnegC (complIntCF b c d k (Int.negSucc n))
    rw [complPosC,complNegSuccC,negNegC]
theorem intEvenNegC (z:Int):Even (Int.neg z) ↔ Even z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change Even (Int.negSucc n) ↔ Even (Int.ofNat (n+1))
      exact (negSuccEvenC n).trans ((natEvenSuccC n).symm.trans (evenOfNatC (n+1)).symm)
  | negSucc n =>
    change Even (Int.ofNat (n+1)) ↔ Even (Int.negSucc n)
    exact (evenOfNatC (n+1)).trans ((natEvenSuccC n).trans (negSuccEvenC n).symm)
theorem exactNormNeg (b c d:R)(z:Int):normCF b c d (Int.neg z)=rnegC (normCF b c d z) := by
  unfold normCF
  by_cases e:Even z
  · have en:Even (Int.neg z):=(intEvenNegC z).mpr e
    rw [if_pos e,if_pos en,preNegC,negMulC]
  · have en:¬Even (Int.neg z):=fun h=>e ((intEvenNegC z).mp h)
    rw [if_neg e,if_neg en,preNegC,negMulC]
private theorem sqC' (x:R):x^2=x*x := by rw [pow_succ,pow_one]
private theorem negSqC' (x:R):(rnegC x)^2=x^2 := by rw [sqC',sqC',negMulNegC]
theorem negOneShift (z:Int):Int.neg z-1=Int.neg (z+1) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change Int.ofNat ((n+1)+1) - Int.ofNat 1 = Int.ofNat (n+1)
      exact ofNatSubC (n+1) 1
theorem negTwoShift (z:Int):Int.neg z-2=Int.neg (z+2) := by
  cases z with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    rcases n with _|_|n
    · rfl
    · rfl
    · change Int.ofNat ((n+1)+2) - Int.ofNat 2 = Int.ofNat (n+1)
      exact ofNatSubC (n+1) 2
theorem posOneShift (z:Int):Int.neg z+1=Int.neg (z-1) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [show Int.ofNat (n+1)-1=Int.ofNat n from ofNatSubC n 1]
      change Int.subNatNat 1 (n+1)=Int.neg (Int.ofNat n)
      cases n <;> rfl
  | negSucc n => cases n <;> rfl
theorem posTwoShift (z:Int):Int.neg z+2=Int.neg (z-2) := by
  cases z with
  | ofNat n =>
    rcases n with _|_|n
    · rfl
    · rfl
    · rw [show Int.ofNat (n+2)-2=Int.ofNat n from ofNatSubC n 2]
      change Int.subNatNat 2 (n+2)=Int.neg (Int.ofNat n)
      cases n <;> rfl
  | negSucc n => rcases n with _|_|n <;> rfl
theorem exactComplTwoNeg (b c d:R)(z:Int):complTwoCF b c d (Int.neg z)=complTwoCF b c d z := by
  unfold complTwoCF
  rw [negOneShift,negTwoShift,posOneShift,posTwoShift]
  repeat rw [preNegC]
  repeat rw [negSqC']
  rw [mulNegC,negMulC]
  -- -A - -B = B - A; then commute the products.
  have swap (x y:R):rnegC x-rnegC y=y-x := by
    apply add_right_cancel (b:=rnegC y)
    rw [sub_add_cancel]
    rw [sub_eq_add_neg,add_assoc,add_comm (rnegC x) (rnegC y)]
    rw [←add_assoc, add_comm y (rnegC y),negAddC,zero_add]
  rw [swap,mul_comm (preNormIntCF (b^4) c d (z+2)) (preNormIntCF (b^4) c d (z-1)^2),mul_comm (preNormIntCF (b^4) c d (z+1)^2) (preNormIntCF (b^4) c d (z-2))]
  by_cases e:Even z
  · rw [if_pos ((intEvenNegC z).mpr e),if_pos e]
  · rw [if_neg (fun h=>e ((intEvenNegC z).mp h)),if_neg e]
#print axioms complPosC
#print axioms complNegC
#print axioms intEvenNegC
#print axioms exactNormNeg
#print axioms negOneShift
#print axioms negTwoShift
#print axioms posOneShift
#print axioms posTwoShift
#print axioms exactComplTwoNeg
end Peanlib.EDSRec
