import SignedRecPort
namespace Peanlib.EDSRec
local instance (priority:=10000) normEvenInst : DecidablePred (fun n:Int=>Even n) := cleanIntDec
variable {R:Type u} [CommRing R]
private theorem mulCenter (m a c:R):m*(a*c)=(a*m)*c :=
 (mul_assoc m a c).symm.trans (congrArg (fun z:R=>z*c) (mul_comm m a))
private theorem mulRightCommC (a b c:R):(a*b)*c=(a*c)*b :=
 (mul_assoc a b c).trans ((congrArg (fun z:R=>a*z) (mul_comm b c)).trans (mul_assoc a c b).symm)
private theorem intDoubleC (a:Int):2*a=a+a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.two_mul n)
  | negSucc n =>
    change -(Int.ofNat (2*(n+1))) = Int.negSucc (n+n+1)
    rw [Nat.two_mul,Nat.add_succ,Nat.succ_add]
    rfl

theorem exactPreMulCompl (b c d:R)(k:Int) :
    preNormIntCF (b^4) c d k * complTwoCF b c d k =
      preNormIntCF (b^4) c d (2*k)*(if Even k then 1 else b) := by
  unfold complTwoCF
  rw [←mul_assoc,mul_sub,exactPreEvenSigned]
  exact congrArg (fun z:R=>z*(if Even k then 1 else b))
    (congrArg₂ (·-·) (mulCenter _ _ _) (mulCenter _ _ _))

theorem exactNormMulCompl (b c d:R)(k:Int) :
    normCF b c d k*complTwoCF b c d k=normCF b c d (2*k) := by
  unfold normCF
  have e:Even (2*k):=⟨k,intDoubleC k⟩
  rw [mulRightCommC,exactPreMulCompl,if_pos e]
  by_cases h:Even k
  · rw [if_pos h,if_pos h,mul_one]
  · rw [if_neg h,if_neg h,mul_one]

theorem exactNormDvdDouble (b c d:R)(k:Int) : normCF b c d k ∣ normCF b c d (2*k) :=
  ⟨complTwoCF b c d k,(exactNormMulCompl b c d k).symm⟩
#print axioms exactPreMulCompl
#print axioms exactNormMulCompl
#print axioms exactNormDvdDouble
end Peanlib.EDSRec
