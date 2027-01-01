import SignedComplPort
namespace Peanlib.EDSRec
open Peanlib.Compare
variable {R:Type u} [CommRing R]
private theorem intZeroMulC (z:Int):0*z=0 := by
  cases z with
  | ofNat n =>
    change Int.ofNat (0*n)=0
    rw [Nat.zero_mul]
    rfl
  | negSucc n =>
    change Int.neg (Int.ofNat (0*(n+1)))=0
    rw [Nat.zero_mul]
    rfl
theorem intNegMulC (a b:Int):Int.neg a*b=Int.neg (a*b) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      change (0:Int)*b=Int.neg (0*b)
      rw [intZeroMulC]
      rfl
    | succ m =>
      cases b with
      | ofNat n => rfl
      | negSucc n =>
        change Int.ofNat ((m+1)*(n+1))=Int.neg (Int.neg (Int.ofNat ((m+1)*(n+1))))
        exact (Int.neg_neg _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      change Int.ofNat ((m+1)*n)=Int.neg (Int.neg (Int.ofNat ((m+1)*n)))
      cases n <;> rfl
    | negSucc n => rfl
private theorem intMulNegC (a b:Int):a*Int.neg b=Int.neg (a*b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
    | negSucc n =>
      change Int.ofNat (m*(n+1))=Int.neg (Int.neg (Int.ofNat (m*(n+1))))
      exact (Int.neg_neg _).symm
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        change Int.ofNat ((m+1)*(n+1))=Int.neg (Int.neg (Int.ofNat ((m+1)*(n+1))))
        rfl
    | negSucc n => rfl
theorem complEvenPosC (b c d:R)(k:Int)(m:Nat):
    complIntCF b c d k (2*Int.ofNat m)=complIntCF b c d k (Int.ofNat m)*complTwoCF b c d (Int.ofNat m*k) := by
  cases m with
  | zero =>
    change complIntCF b c d k (Int.ofNat 0)=complIntCF b c d k (Int.ofNat 0)*complTwoCF b c d (0*k)
    rw [complPosC,complZeroC,zero_mul]
  | succ m =>
    change complIntCF b c d k (Int.ofNat (2*(m+1)))=complIntCF b c d k (Int.ofNat (m+1))*complTwoCF b c d (Int.ofNat (m+1)*k)
    rw [complPosC,complPosC,exactComplEven]
    rfl
theorem exactComplEvenSigned (b c d:R)(k z:Int):
    complIntCF b c d k (2*z)=complIntCF b c d k z*complTwoCF b c d (z*k) := by
  cases z with
  | ofNat m=> exact complEvenPosC b c d k m
  | negSucc m=>
    change complIntCF b c d k (2*Int.neg (Int.ofNat (m+1)))=
      complIntCF b c d k (Int.neg (Int.ofNat (m+1)))*complTwoCF b c d (Int.neg (Int.ofNat (m+1))*k)
    rw [intMulNegC,intNegMulC,complNegC,complNegC,exactComplTwoNeg,complEvenPosC,negMulC]
#print axioms intZeroMulC
#print axioms intNegMulC
#print axioms intMulNegC
#print axioms complEvenPosC
#print axioms exactComplEvenSigned
end Peanlib.EDSRec
