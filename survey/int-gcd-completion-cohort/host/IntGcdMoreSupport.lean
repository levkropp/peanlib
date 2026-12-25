import IntGcdSupport
import ModeqPort_0c884883ada34103
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
theorem dvdZeroRemCF (d x:Int) : d∣x ↔ x%d=0 := by
  have H:=(dvdBridge (encode d) (encode x) (decode_encode _) (decode_encode _)).symm.trans
    (modEqBridge (encode d) (encode x) (natCode 0) (decode_encode _) (decode_encode _) (natCode_correct 0))
  change d∣x ↔ x%d=0%d at H
  rw [zeroRem] at H
  exact H

private theorem move4CF (a b c d:Nat) : (a+b)+(c+d)=(a+d)+(b+c) := by
  calc
    _ = a+(b+(c+d)) := Nat.add_assoc _ _ _
    _ = a+((b+c)+d) := congrArg (fun z=>a+z) (Nat.add_assoc _ _ _).symm
    _ = a+(d+(b+c)) := congrArg (fun z=>a+z) (Nat.add_comm _ _)
    _ = _ := (Nat.add_assoc _ _ _).symm

private theorem codeEqCF {a b c d:Nat} (p:a=b) (q:c=d) : Code.mk a c=Code.mk b d := by
  cases p;cases q;rfl

private theorem addMulCF (a b c:Nat) : (a+b)*c=a*c+b*c := by
  calc
    _ = c*(a+b) := Nat.mul_comm _ _
    _ = c*a+c*b := Nat.mul_add _ _ _
    _ = a*c+c*b := congrArg (fun z=>z+c*b) (Nat.mul_comm _ _)
    _ = _ := congrArg (fun z=>a*c+z) (Nat.mul_comm _ _)

theorem rawMulAssocCF (a b c:Code) : rawMul (rawMul a b) c=rawMul a (rawMul b c) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  unfold rawMul
  simp only [Nat.mul_add,addMulCF,Peanlib.Compare.mulAssoc]
  apply codeEqCF <;> exact move4CF _ _ _ _

theorem intMulAssocCF (a b c:Int) : a*b*c=a*(b*c) := by
  let A:=encode a;let B:=encode b;let C:=encode c
  have H:=mul_correct (rawMul A B) C (mul_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)
  have K:=mul_correct A (rawMul B C) (decode_encode a) (mul_correct _ _ (decode_encode b) (decode_encode c))
  exact H.symm.trans ((congrArg decode (rawMulAssocCF A B C)).trans K)

theorem commonDvdCF (d n x:Int) (hd:d∣n) : d∣x%n ↔ d∣x := by
  obtain ⟨q,hq⟩:=hd
  have E:=edivDecompose x n
  have F:n*(x/n)=d*(q*(x/n)) := (congrArg (fun v=>v*(x/n)) hq).trans (intMulAssocCF _ _ _)
  rw [F] at E
  have K:=intCongrOfDecomp x d (q*(x/n)) (x%n) E
  change x%d=(x%n)%d at K
  exact (dvdZeroRemCF _ _).trans ((iff_of_eq (congrArg (fun v:Int=>v=0) K.symm)).trans (dvdZeroRemCF _ _).symm)

private theorem rawMulSubCF (a b c:Code) :
    rawMul (rawAdd a (rawNeg b)) c=rawAdd (rawMul a c) (rawNeg (rawMul b c)) := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  cases c with | mk c1 c2 =>
  unfold rawMul rawAdd rawNeg
  simp only [addMulCF]
  apply codeEqCF <;> exact Nat.add_add_add_comm _ _ _ _

theorem subMulCF (a b c:Int) : (a-b)*c=a*c-b*c := by
  let A:=encode a;let B:=encode b;let C:=encode c
  have H:=mul_correct (rawAdd A (rawNeg B)) C (add_correct _ _ (decode_encode a) (neg_correct _ (decode_encode b))) (decode_encode c)
  have K:=add_correct (rawMul A C) (rawNeg (rawMul B C)) (mul_correct _ _ (decode_encode a) (decode_encode c)) (neg_correct _ (mul_correct _ _ (decode_encode b) (decode_encode c)))
  exact H.symm.trans ((congrArg decode (rawMulSubCF A B C)).trans K)

private theorem rawMulCommCF (a b:Code) : rawMul a b=rawMul b a := by
  cases a with | mk a1 a2 =>
  cases b with | mk b1 b2 =>
  unfold rawMul
  apply codeEqCF
  · rw [Nat.mul_comm a1 b1,Nat.mul_comm a2 b2]
  · rw [Nat.mul_comm a2 b1,Nat.mul_comm a1 b2,Nat.add_comm]

theorem intMulCommCF (a b:Int) : a*b=b*a := by
  let A:=encode a;let B:=encode b
  exact (mul_correct A B (decode_encode a) (decode_encode b)).symm.trans ((congrArg decode (rawMulCommCF A B)).trans (mul_correct B A (decode_encode b) (decode_encode a)))

theorem mulSubCF (a b c:Int) : a*(b-c)=a*b-a*c :=
  (intMulCommCF _ _).trans ((subMulCF _ _ _).trans ((congrArg (fun v=>v-c*a) (intMulCommCF b a)).trans (congrArg (fun v=>a*b-v) (intMulCommCF c a))))

theorem positiveDivMagnitudeCF (m:Int) (d:Nat) (hm:0<m) :
    (m/(d:Int)).natAbs=m.natAbs/d := by
  cases m with
  | ofNat a => rfl
  | negSucc a => cases hm

theorem nonzeroPositiveMagnitudeCF (m:Int) (hm:0<m) : 0<m.natAbs := by
  cases m with
  | ofNat a => exact intNatLt.mp hm
  | negSucc a => cases hm
end Peanlib.SignedMagnitude
#print axioms Peanlib.SignedMagnitude.dvdZeroRemCF
#print axioms Peanlib.SignedMagnitude.commonDvdCF

#print axioms Peanlib.SignedMagnitude.rawMulAssocCF
#print axioms Peanlib.SignedMagnitude.intMulAssocCF
#print axioms Peanlib.SignedMagnitude.move4CF
#print axioms Peanlib.SignedMagnitude.codeEqCF

#print axioms Peanlib.SignedMagnitude.subMulCF
#print axioms Peanlib.SignedMagnitude.intMulCommCF
#print axioms Peanlib.SignedMagnitude.mulSubCF
#print axioms Peanlib.SignedMagnitude.positiveDivMagnitudeCF
#print axioms Peanlib.SignedMagnitude.nonzeroPositiveMagnitudeCF
