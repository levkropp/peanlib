import IntPrimeSupport
import IntFibRecPort_fib_add_two
namespace Peanlib.IntFibRecPort
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedCongr Peanlib.SignedDiv Peanlib.IntXgcd Peanlib.ZModInt Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000

theorem intAddAssocClean (a b c:Int) : (a+b)+c=a+(b+c) := by
  let A:=encode a; let B:=encode b; let C:=encode c
  have h : rawAdd (rawAdd A B) C = rawAdd A (rawAdd B C) := by
    change Code.mk ((A.pos+B.pos)+C.pos) ((A.neg+B.neg)+C.neg) = Code.mk (A.pos+(B.pos+C.pos)) (A.neg+(B.neg+C.neg))
    exact congrArg₂ Code.mk (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  exact (add_correct _ _ (add_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).symm.trans ((congrArg decode h).trans (add_correct _ _ (decode_encode a) (add_correct _ _ (decode_encode b) (decode_encode c))))
theorem intAddAddCommClean (a b c d:Int) : (a+b)+(c+d)=(a+c)+(b+d) := by
  calc
    (a+b)+(c+d) = a+(b+(c+d)) := intAddAssocClean _ _ _
    _ = a+((b+c)+d) := congrArg (a+·) (intAddAssocClean _ _ _).symm
    _ = a+((c+b)+d) := congrArg (fun z:Int=>a+(z+d)) (intAddCommCF b c)
    _ = a+(c+(b+d)) := congrArg (a+·) (intAddAssocClean _ _ _)
    _ = (a+c)+(b+d) := (intAddAssocClean _ _ _).symm
theorem intMulAddClean (a b c:Int) : a*(b+c)=a*b+a*c := (intMulCommXCF _ _).trans ((intAddMulCF b c a).trans (congrArg₂ Int.add (intMulCommXCF b a) (intMulCommXCF c a)))
theorem intTwoMulClean (a : Int) : 2*a=a+a := by
  have e : (1+1:Int)*a=1*a+1*a := intAddMulCF 1 1 a
  change 2*a=1*a+1*a at e
  exact e.trans (congrArg₂ Int.add ((intMulCommXCF 1 a).trans (intMulOneCF a)) ((intMulCommXCF 1 a).trans (intMulOneCF a)))
theorem minusOnePlusOne (m : Int) : (m-1)+1=m := by
  change (m+(-1))+1=m
  exact (intAddAssocClean _ _ _).trans (addZeroCF m)
theorem minusOnePlusTwo (m : Int) : (m-1)+2=m+1 := by
  change (m+(-1))+2=m+1
  exact intAddAssocClean _ _ _

theorem seqBack (F G : Int→Int) (hf:∀ n,F (n+2)=F n+F (n+1)) (hg:∀ n,G (n+2)=G n+G (n+1)) (n:Int) (h1:F (n+1)=G (n+1)) (h2:F (n+2)=G (n+2)) : F n=G n := by
  calc
    F n=F (n+2)-F (n+1) := ((congrArg (fun x:Int=>x-F (n+1)) (hf n)).trans (signedSubSumRightCF _ _)).symm
    _=G (n+2)-G (n+1) := congrArg₂ Int.sub h2 h1
    _=G n := (congrArg (fun x:Int=>x-G (n+1)) (hg n)).trans (signedSubSumRightCF _ _)
theorem seqUnique (F G : Int→Int) (hf:∀ n,F (n+2)=F n+F (n+1)) (hg:∀ n,G (n+2)=G n+G (n+1)) (h0:F 0=G 0) (h1:F 1=G 1) : ∀ n,F n=G n := by
  have up (n : Nat) : F (Int.ofNat n)=G (Int.ofNat n) ∧ F (Int.ofNat (n+1))=G (Int.ofNat (n+1)) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      have e := (hf (Int.ofNat n)).trans ((congrArg₂ Int.add ih.1 ih.2).trans (hg (Int.ofNat n)).symm)
      exact ⟨ih.2,e⟩
  have down (n : Nat) : F (Int.negSucc n)=G (Int.negSucc n) ∧ F (Int.negSucc n+1)=G (Int.negSucc n+1) := by
    induction n with
    | zero =>
      have hA : F (Int.negSucc 0+1)=G (Int.negSucc 0+1) := by change F 0=G 0; exact h0
      have hB : F (Int.negSucc 0+2)=G (Int.negSucc 0+2) := by change F 1=G 1; exact h1
      exact ⟨seqBack F G hf hg (Int.negSucc 0) hA hB,hA⟩
    | succ n ih =>
      have e1 := negSuccAddOneCF n
      have e2 : Int.negSucc n.succ+2=Int.negSucc n+1 := by
        cases n with
        | zero=>rfl
        | succ n=>exact (negSuccAddTwoCF n).trans (negSuccAddOneCF n).symm
      have hA : F (Int.negSucc n.succ+1)=G (Int.negSucc n.succ+1) := by rw [e1]; exact ih.1
      have hB : F (Int.negSucc n.succ+2)=G (Int.negSucc n.succ+2) := by rw [e2]; exact ih.2
      exact ⟨seqBack F G hf hg _ hA hB,hA⟩
  intro n
  cases n with
  | ofNat n=>exact (up n).1
  | negSucc n=>exact (down n).1

theorem fibAddRec (H : FibStepCert) (m n:Int) : iFib (m+n)=iFib (m-1)*iFib n+iFib m*iFib (n+1) := by
  let A := iFib (m-1)
  let B := iFib m
  let F := fun n:Int=>iFib (m+n)
  let G := fun n:Int=>A*iFib n+B*iFib (n+1)
  have hf (n:Int) : F (n+2)=F n+F (n+1) := by
    change iFib (m+(n+2))=iFib (m+n)+iFib (m+(n+1))
    rw [←intAddAssocClean,←intAddAssocClean]
    exact fibStepSignedCF H (m+n)
  have hg (n:Int) : G (n+2)=G n+G (n+1) := by
    have shift : (n+2)+1=(n+1)+2 := by
      calc
        (n+2)+1 = n+(2+1) := intAddAssocClean _ _ _
        _ = n+(1+2) := rfl
        _ = (n+1)+2 := (intAddAssocClean _ _ _).symm
    have shift2 : (n+1)+1=n+2 := intAddAssocClean _ _ _
    change A*iFib (n+2)+B*iFib ((n+2)+1)=(A*iFib n+B*iFib (n+1))+(A*iFib (n+1)+B*iFib ((n+1)+1))
    calc
      _ = A*(iFib n+iFib (n+1))+B*(iFib (n+1)+iFib (n+2)) := congrArg₂ Int.add (congrArg (A*·) (fibStepSignedCF H n)) (congrArg (B*·) ((congrArg iFib shift).trans ((fibStepSignedCF H (n+1)).trans (congrArg (iFib (n+1)+·) (congrArg iFib shift2)))))
      _ = (A*iFib n+B*iFib (n+1))+(A*iFib (n+1)+B*iFib (n+2)) := by
        rw [intMulAddClean,intMulAddClean]
        exact intAddAddCommClean _ _ _ _
      _ = _ := by rw [shift2]
  have hz : F 0=G 0 := by
    change iFib (m+0)=A*iFib 0+B*iFib (0+1)
    rw [addZeroCF]
    change B=A*0+B*1
    rw [Int.mul_zero,intMulOneCF,zeroAddCF]
  have ho : F 1=G 1 := by
    change iFib (m+1)=A*iFib 1+B*iFib (1+1)
    change iFib (m+1)=A*1+B*1
    rw [intMulOneCF,intMulOneCF]
    have e:=fibStepSignedCF H (m-1)
    rw [minusOnePlusOne,minusOnePlusTwo] at e
    exact e
  exact seqUnique F G hf hg hz ho n
end Peanlib.IntFibRecPort
#print axioms Peanlib.IntFibRecPort.intAddAssocClean
#print axioms Peanlib.IntFibRecPort.seqUnique
#print axioms Peanlib.IntFibRecPort.fibAddRec
