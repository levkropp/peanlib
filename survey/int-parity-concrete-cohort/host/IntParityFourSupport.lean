import IntParitySupport
namespace Peanlib.IntParityFour
open Peanlib.IntParity Peanlib.IntFib Peanlib.IntFibRec Peanlib.IntXgcd Peanlib.SignedBits Peanlib.SignedDiv Peanlib.SignedEncoding Peanlib.SignedCongr
theorem rawAddAssocCF (a b c:Code) : rawAdd (rawAdd a b) c=rawAdd a (rawAdd b c) := by
  cases a;cases b;cases c;unfold rawAdd
  apply congrArg₂ Code.mk <;> exact Nat.add_assoc _ _ _
theorem intAddAssocCF (a b c:Int) : (a+b)+c=a+(b+c) := by
  let A:=encode a;let B:=encode b;let C:=encode c
  exact (add_correct _ _ (add_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).symm.trans
    ((congrArg decode (rawAddAssocCF A B C)).trans (add_correct _ _ (decode_encode a) (add_correct _ _ (decode_encode b) (decode_encode c))))
theorem intMulAddCF (a b c:Int) : a*(b+c)=a*b+a*c :=
  (Peanlib.ZModInt.intMulCommXCF _ _).trans ((intAddMulCF _ _ _).trans (congrArg₂ (fun x y:Int=>x+y) (Peanlib.ZModInt.intMulCommXCF _ _) (Peanlib.ZModInt.intMulCommXCF _ _)))
theorem intSubAddCF (a b:Int) : (a-b)+b=a := by
  let A:=encode a;let B:=encode b
  have hh:Eqv (rawAdd (rawAdd A (rawNeg B)) B) A := by
    change ((A.pos+B.neg)+B.pos)+A.neg=((A.neg+B.pos)+B.neg)+A.pos
    rw [Nat.add_assoc A.pos B.neg B.pos,Nat.add_assoc A.neg B.pos B.neg,Nat.add_comm B.neg B.pos]
    exact (Nat.add_right_comm A.pos (B.pos+B.neg) A.neg).trans ((congrArg (fun t=>t+(B.pos+B.neg)) (Nat.add_comm A.pos A.neg)).trans (Nat.add_right_comm A.neg (B.pos+B.neg) A.pos).symm)
  exact (add_correct (rawAdd A (rawNeg B)) B (add_correct _ _ (decode_encode a) (neg_correct _ (decode_encode b))) (decode_encode b)).symm.trans (((eqv_iff _ _).mp hh).trans (decode_encode _))
theorem oddSumIdentityCF (k l:Int) : (2*k+1)+(2*l+1)=2*(k+l+1) := by
  rw [intMulAddCF,intMulAddCF]
  change (2*k+1)+(2*l+1)=(2*k+2*l)+2
  calc
    _=2*k+(1+(2*l+1)):=intAddAssocCF _ _ _
    _=2*k+(2*l+(1+1)):=congrArg (fun x:Int=>2*k+x) ((intAddAssocCF _ _ _).symm.trans ((congrArg (fun x:Int=>x+1) (intAddCommCF 1 (2*l))).trans (intAddAssocCF _ _ _)))
    _=_:=(intAddAssocCF _ _ _).symm
theorem oddDiffIdentityCF (k l:Int) : (2*k+1)-(2*l+1)=2*(k-l) := by
  apply intAddCancelLeft (a:=2*l+1)
  have L:(2*l+1)+((2*k+1)-(2*l+1))=2*k+1:=(intAddCommCF _ _).trans (intSubAddCF _ _)
  have R:(2*l+1)+2*(k-l)=2*k+1:=by
    calc
      _=(2*l+2*(k-l))+1:=(intAddAssocCF _ _ _).trans ((congrArg (fun z:Int=>2*l+z) (intAddCommCF _ _)).trans (intAddAssocCF _ _ _).symm)
      _=2*(l+(k-l))+1:=congrArg (fun z:Int=>z+1) (intMulAddCF _ _ _).symm
      _=_:=congrArg (fun z:Int=>2*z+1) ((intAddCommCF _ _).trans (intSubAddCF _ _))
  exact L.trans R.symm
theorem fourDvdAddOrSubCF (H:NatParityCert) {a b:Int} (ha:iOdd a) (hb:iOdd b) : (4:Int)∣a+b∨(4:Int)∣a-b := by
  obtain ⟨k,hk⟩:=ha; obtain ⟨l,hl⟩:=hb
  cases evenOrOddCF H (k+l) with
  | inl h=>
    apply Or.inr
    have e:Even (k-l):=(evenSubCF H k l).mpr ((evenAddCF H k l).mp h)
    obtain ⟨m,hm⟩:=e
    refine ⟨m,?_⟩
    rw [hk,hl,oddDiffIdentityCF,hm,←twoMulCF m,←intMulAssocCF]
    rfl
  | inr h=>
    apply Or.inl
    have e:Even (k+l+1):=(Peanlib.IntParity.evenNextCF H _).mpr (oddNotEvenCF h)
    obtain ⟨m,hm⟩:=e
    refine ⟨m,?_⟩
    rw [hk,hl,oddSumIdentityCF,hm,←twoMulCF m,←intMulAssocCF]
    rfl
end Peanlib.IntParityFour
#print axioms Peanlib.IntParityFour.fourDvdAddOrSubCF
