import ZBinaryNat

namespace Peanlib.BinaryNat
open Peanlib.SignedEncoding

theorem zEq (z w:ZNum) (x y : Code) (h:decode x=zVal z) (k:decode y=zVal w) : Eqv x y ↔ z=w :=
  (eqBridge x y h k).trans ⟨zInj _ _,congrArg zVal⟩

theorem zNegVal (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawNeg x)=zVal (-z) := (neg_correct x h).trans (zNeg z).symm

theorem zSuccVal (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawAdd x (natCode 1))=zVal z.succ :=
  (add_correct _ _ h (natCode_correct 1)).trans (zSucc z).symm

theorem zPredVal (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawAdd x (rawNeg (natCode 1)))=zVal z.pred :=
  (add_correct _ _ h (neg_correct _ (natCode_correct 1))).trans (zPred z).symm

theorem zBit0Val (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawAdd x x)=zVal z.bit0 :=
  (add_correct _ _ h h).trans (zBit0 z).symm

theorem zBit1Val (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawAdd (rawAdd x x) (natCode 1))=zVal z.bit1 :=
  (add_correct _ _ (add_correct _ _ h h) (natCode_correct 1)).trans (zBit1 z).symm

theorem zBitm1Val (z:ZNum) (x:Code) (h:decode x=zVal z) :
    decode (rawAdd (rawAdd x x) (rawNeg (natCode 1)))=zVal z.bitm1 :=
  (add_correct _ _ (add_correct _ _ h h) (neg_correct _ (natCode_correct 1))).trans (zBitm1 z).symm

theorem zpVal (p : PosNum) {n:Nat} (h:pVal p=n) : decode (natCode n)=zVal (ZNum.pos p) :=
   (natCode_correct n).trans ((congrArg Int.ofNat h.symm).trans (zpNat p).symm)
theorem znVal (p : PosNum) {n:Nat} (h:pVal p=n) : decode (rawNeg (natCode n))=zVal (ZNum.neg p) :=
   (neg_correct _ (natCode_correct n)).trans ((congrArg (fun a : Nat => -(a:Int)) h.symm).trans (znNat p).symm)
theorem toZVal' (p : Num) {n:Nat} (h:nVal p=n) : decode (natCode n)=zVal p.toZNum :=
  (natCode_correct n).trans ((congrArg Int.ofNat h.symm).trans (toZVal p).symm)
theorem toZNVal' (p : Num) {n:Nat} (h:nVal p=n) : decode (rawNeg (natCode n))=zVal p.toZNumNeg :=
  (neg_correct _ (natCode_correct n)).trans ((congrArg (fun a : Nat => -(a:Int)) h.symm).trans (toZNVal p).symm)
theorem zeroZVal : decode (natCode 0)=zVal ZNum.zero := rfl
end Peanlib.BinaryNat

#print axioms Peanlib.BinaryNat.zEq
#print axioms Peanlib.BinaryNat.zNegVal
#print axioms Peanlib.BinaryNat.zSuccVal
#print axioms Peanlib.BinaryNat.zPredVal
#print axioms Peanlib.BinaryNat.zBit0Val
#print axioms Peanlib.BinaryNat.zBit1Val
#print axioms Peanlib.BinaryNat.zBitm1Val
#print axioms Peanlib.BinaryNat.zpVal
#print axioms Peanlib.BinaryNat.znVal
#print axioms Peanlib.BinaryNat.toZVal'
#print axioms Peanlib.BinaryNat.toZNVal'
#print axioms Peanlib.BinaryNat.zeroZVal
