import IntBitSupport
namespace Peanlib.SignedBits
open Peanlib.Compare Peanlib.SignedDiv Peanlib.SignedEncoding

def leftSteps (x:Int) : Nat→Int
  | 0 => x
  | n+1 => Int.bit false (leftSteps x n)
def rightSteps (x:Int) : Nat→Int
  | 0 => x
  | n+1 => Int.div2 (rightSteps x n)

theorem leftStepsOfNatCF (a n:Nat) : leftSteps (Int.ofNat a) n=Int.ofNat (Nat.shiftLeft' false a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.bit false (leftSteps (Int.ofNat a) n)=Int.ofNat (Nat.bit false (Nat.shiftLeft' false a n))
    rw [ih,signedBitPosCF]

theorem leftStepsNegSuccCF (a n:Nat) : leftSteps (Int.negSucc a) n=Int.negSucc (Nat.shiftLeft' true a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.bit false (leftSteps (Int.negSucc a) n)=Int.negSucc (Nat.bit true (Nat.shiftLeft' true a n))
    rw [ih,signedBitNegCF];rfl

theorem rightStepsOfNatCF (a n:Nat) : rightSteps (Int.ofNat a) n=Int.ofNat (a >>> n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.div2 (rightSteps (Int.ofNat a) n)=Int.ofNat ((a >>> n)/2)
    rw [ih];rfl

theorem rightStepsNegSuccCF (a n:Nat) : rightSteps (Int.negSucc a) n=Int.negSucc (a >>> n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.div2 (rightSteps (Int.negSucc a) n)=Int.negSucc ((a >>> n)/2)
    rw [ih];rfl

theorem shiftLeftPosCF (x:Int) (n:Nat) : x <<< (n:Int)=leftSteps x n := by
  cases x with
  | ofNat a => exact (leftStepsOfNatCF a n).symm
  | negSucc a => exact (leftStepsNegSuccCF a n).symm

theorem shiftRightPosCF (x:Int) (n:Nat) : x >>> (n:Int)=rightSteps x n := by
  cases x with
  | ofNat a =>
    cases n with
    | zero => rfl
    | succ n => exact (rightStepsOfNatCF a n.succ).symm
  | negSucc a =>
    cases n with
    | zero => rfl
    | succ n => exact (rightStepsNegSuccCF a n.succ).symm

theorem rightStepsFirstCF (x:Int) (n:Nat) : rightSteps x n.succ=rightSteps (Int.div2 x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.div2 (rightSteps x n.succ)=Int.div2 (rightSteps (Int.div2 x) n)
    exact congrArg Int.div2 ih

theorem leftStepsAddCF (x:Int) (n k:Nat) : leftSteps x (n+k)=leftSteps (leftSteps x n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (Int.bit false) ih

theorem rightStepsAddCF (x:Int) (n k:Nat) : rightSteps x (n+k)=rightSteps (rightSteps x n) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Int.div2 ih

theorem negNegCF (x:Int) : -(-x)=x := by
  cases x with
  | ofNat a => cases a <;> rfl
  | negSucc a => rfl

theorem subNatNatZeroCF (n:Nat) : Int.subNatNat n 0=Int.ofNat n :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub n)

theorem subNatNatNegCF (n:Nat) : Int.subNatNat 0 n=-(n:Int) := by
  cases n with
  | zero => rfl
  | succ n => exact Peanis.Analysis.Difference.neg n

theorem subNatNatSuccCF (a b:Nat) : Int.subNatNat a.succ b.succ=Int.subNatNat a b := by
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]

theorem shiftCancelCF (H:NatSplitCert) (x:Int) (n j:Nat) :
    x <<< Int.subNatNat n j=rightSteps (leftSteps x n) j := by
  induction n generalizing j with
  | zero =>
    rw [subNatNatNegCF]
    exact shiftRightPosCF x j
  | succ n ih =>
    cases j with
    | zero =>
      rw [subNatNatZeroCF]
      exact shiftLeftPosCF x n.succ
    | succ j =>
      rw [subNatNatSuccCF,ih,rightStepsFirstCF]
      change rightSteps (leftSteps x n) j=rightSteps (Int.div2 (Int.bit false (leftSteps x n))) j
      rw [signedDiv2BitCF H]

theorem shiftAddSignCF (H:NatSplitCert) (x:Int) (n:Nat) (k:Int) :
    x <<< ((n:Int)+k)=(x <<< (n:Int)) <<< k := by
  cases k with
  | ofNat k =>
    change x <<< (Int.ofNat (n+k)) = (x <<< (n:Int)) <<< (Int.ofNat k)
    exact (shiftLeftPosCF x (n+k)).trans ((leftStepsAddCF x n k).trans ((congrArg (fun a:Int=>leftSteps a k) (shiftLeftPosCF x n).symm).trans (shiftLeftPosCF (x <<< (n:Int)) k).symm))
  | negSucc k =>
    change x <<< Int.subNatNat n k.succ = (x <<< (n:Int)) <<< Int.negSucc k
    rw [shiftCancelCF H,shiftLeftPosCF]
    exact (shiftRightPosCF (leftSteps x n) k.succ).symm

theorem shiftSubSignCF (H:NatSplitCert) (x:Int) (n:Nat) (k:Int) :
    x <<< ((n:Int)-k)=(x <<< (n:Int)) >>> k :=
  shiftAddSignCF H x n (-k)

theorem natShiftSuccCF (a n:Nat) : a <<< n.succ = 2*(a<<<n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change ((2*a) <<< n.succ)=2*((2*a) <<< n)
    exact ih (2*a)

theorem natShiftFalseCF (a n:Nat) : Nat.shiftLeft' false a n=a<<<n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.bit false (Nat.shiftLeft' false a n)=a<<<n.succ
    rw [Nat.bit_val]
    change 2*Nat.shiftLeft' false a n+0=a<<<n.succ
    rw [Nat.add_zero,ih,natShiftSuccCF]

theorem natShiftTrueCF (a n:Nat) : Nat.shiftLeft' true a n+1=(a+1)<<<n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.bit true (Nat.shiftLeft' true a n)+1=(a+1)<<<n.succ
    rw [Nat.bit_val,natShiftSuccCF,←ih]
    rfl

theorem signedShiftNatLeftCF (x:Int) (n:Nat) : x <<< (n:Int)=x<<<n := by
  cases x with
  | ofNat a => exact congrArg Int.ofNat (natShiftFalseCF a n)
  | negSucc a =>
    change Int.negSucc (Nat.shiftLeft' true a n)=Int.negSucc (((a+1)<<<n)-1)
    exact congrArg Int.negSucc (readSub ((Nat.add_comm 1 _).trans (natShiftTrueCF a n)))

theorem shiftLeftPosCertCF (H:NatSplitCert) (x:Int) (n:Nat) : x <<< (n:Int)=leftSteps x n := by
  have E:=shiftCancelCF H x n 0
  rw [subNatNatZeroCF] at E
  exact E

theorem shiftRightPosCertCF (H:NatSplitCert) (x:Int) (n:Nat) : x >>> (n:Int)=rightSteps x n := by
  have E:=shiftCancelCF H x 0 n
  rw [subNatNatNegCF] at E
  exact E

theorem shiftNegLRCF (H:NatSplitCert) (x n:Int) : x <<< (-n)=x >>> n := by
  cases n with
  | ofNat n =>
    exact (shiftRightPosCertCF H x n).trans (shiftRightPosCertCF H x n).symm
  | negSucc n =>
    exact (shiftLeftPosCertCF H x n.succ).trans (shiftLeftPosCertCF H x n.succ).symm

theorem shiftNegRLCF (H:NatSplitCert) (x n:Int) : x >>> (-n)=x <<< n :=
  (shiftNegLRCF H x (-n)).symm.trans (congrArg (fun a:Int=>x<<<a) (negNegCF n))

theorem rightStepsZeroCF (n:Nat) : rightSteps 0 n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.div2 (rightSteps 0 n)=0
    rw [ih];rfl

theorem leftStepsZeroCF (n:Nat) : leftSteps 0 n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Int.bit false (leftSteps 0 n)=0
    rw [ih];rfl

theorem shiftLeftZeroCF (H:NatSplitCert) (n:Int) : (0:Int) <<< n=0 := by
  cases n with
  | ofNat n => exact (shiftLeftPosCertCF H 0 n).trans (leftStepsZeroCF n)
  | negSucc n => exact (shiftRightPosCertCF H 0 n.succ).trans (rightStepsZeroCF n.succ)

theorem shiftRightZeroCF (H:NatSplitCert) (n:Int) : (0:Int) >>> n=0 :=
  shiftLeftZeroCF H (-n)

theorem shiftRightAddNatCF (H:NatSplitCert) (x:Int) (n k:Nat) :
    x >>> ((n+k:Nat):Int)=(x >>> (n:Int)) >>> (k:Int) :=
  (shiftRightPosCertCF H x (n+k)).trans ((rightStepsAddCF x n k).trans
    ((congrArg (fun a:Int=>rightSteps a k) (shiftRightPosCertCF H x n).symm).trans
      (shiftRightPosCertCF H (x >>> (n:Int)) k).symm))

theorem shiftNatLeftFromGraphCF (H:NatSplitCert) (x:Int) (n:Nat) :
    x <<< (n:Int)=x<<<n :=
  (shiftLeftPosCertCF H x n).trans ((shiftLeftPosCF x n).symm.trans (signedShiftNatLeftCF x n))

theorem shiftNatRightFromGraphCF (H:NatSplitCert) (x:Int) (n:Nat) :
    x >>> (n:Int)=x>>>n := by
  apply (shiftRightPosCertCF H x n).trans
  cases x with
  | ofNat a => exact rightStepsOfNatCF a n
  | negSucc a => exact rightStepsNegSuccCF a n
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.leftStepsOfNatCF
#print axioms Peanlib.SignedBits.leftStepsNegSuccCF
#print axioms Peanlib.SignedBits.rightStepsOfNatCF
#print axioms Peanlib.SignedBits.rightStepsNegSuccCF
#print axioms Peanlib.SignedBits.shiftLeftPosCF
#print axioms Peanlib.SignedBits.shiftRightPosCF
#print axioms Peanlib.SignedBits.rightStepsFirstCF
#print axioms Peanlib.SignedBits.leftStepsAddCF
#print axioms Peanlib.SignedBits.rightStepsAddCF
#print axioms Peanlib.SignedBits.negNegCF
#print axioms Peanlib.SignedBits.subNatNatZeroCF
#print axioms Peanlib.SignedBits.subNatNatNegCF
#print axioms Peanlib.SignedBits.subNatNatSuccCF
#print axioms Peanlib.SignedBits.shiftCancelCF
#print axioms Peanlib.SignedBits.shiftAddSignCF
#print axioms Peanlib.SignedBits.shiftSubSignCF
#print axioms Peanlib.SignedBits.natShiftSuccCF
#print axioms Peanlib.SignedBits.natShiftFalseCF
#print axioms Peanlib.SignedBits.natShiftTrueCF
#print axioms Peanlib.SignedBits.signedShiftNatLeftCF

#print axioms Peanlib.SignedBits.shiftLeftPosCertCF
#print axioms Peanlib.SignedBits.shiftRightPosCertCF
#print axioms Peanlib.SignedBits.shiftNegLRCF
#print axioms Peanlib.SignedBits.shiftNegRLCF
#print axioms Peanlib.SignedBits.rightStepsZeroCF
#print axioms Peanlib.SignedBits.leftStepsZeroCF
#print axioms Peanlib.SignedBits.shiftLeftZeroCF
#print axioms Peanlib.SignedBits.shiftRightZeroCF
#print axioms Peanlib.SignedBits.shiftRightAddNatCF
#print axioms Peanlib.SignedBits.shiftNatLeftFromGraphCF
#print axioms Peanlib.SignedBits.shiftNatRightFromGraphCF
