import Cert
namespace Peanlib.BinaryCastExtra
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedQuad.Difference
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev C := Peanlib.CheckedQuadPort.certificate

theorem pNatInt (a : PosNum) : Int.ofNat (pVal a)=pInt a :=
  (congrArg Int.ofNat (pPredInvCF C.g a)).trans (pIntPredCF C.g a).symm

theorem nNatInt (a : Num) : Int.ofNat (nVal a)=@castNum Int ⟨Int.ofNat 1⟩ ⟨Int.add⟩ ⟨Int.ofNat 0⟩ a := by
  cases a
  · rfl
  · exact pNatInt _

theorem pSubOne (a:PosNum) : PosNum.sub' a 1=(PosNum.pred' a).toZNum := by
  apply (zIntInjCF C.g _ _).mp
  change zInt (Num.sub' (.pos a) (.pos .one))=_
  rw [zSubVal C.g,zToVal]
  change value (pVal a) 1=Int.ofNat (nVal a.pred')
  rw [pPredInvCF C.g a]
  exact (cancel _ 0).trans (pos _)

theorem pOneSub (a:PosNum) : PosNum.sub' 1 a=(PosNum.pred' a).toZNumNeg := by
  apply (zIntInjCF C.g _ _).mp
  change zInt (Num.sub' (.pos .one) (.pos a))=_
  rw [zSubVal C.g,zToNegVal]
  change value 1 (pVal a)=Int.negOfNat (nVal a.pred')
  rw [pPredInvCF C.g a]
  exact (cancel 0 _).trans (negative _)

theorem pBitSum (a:PosNum) : a+a=PosNum.bit0 a := (pEqNatCF C _ _).mp (pAddCF C a a)

theorem zBit0 (n:ZNum) : ZNum.add n n=n.bit0 := by
  cases n with
  | zero => rfl
  | pos a => exact congrArg ZNum.pos (pBitSum a)
  | neg a => exact congrArg ZNum.neg (pBitSum a)

theorem zAddZero (n:ZNum) : ZNum.add n 0=n := by
  apply (zIntInjCF C.g _ _).mp
  rw [zAddCF C]
  exact Int.add_zero _

theorem zSuccValue (n:ZNum) : zInt (ZNum.succ n)=zInt n+1 := by
  cases n with
  | zero => rfl
  | pos a =>
    change zInt (.pos (PosNum.succ a))=zInt (.pos a)+1
    rw [zPosVal,zPosVal,pSuccCF C]
    rfl
  | neg a =>
    change zInt a.pred'.toZNumNeg=zInt (.neg a)+1
    rw [zToNegVal,zNegVal C.g]
    cases nVal a.pred' <;> rfl

theorem zAddOne (n:ZNum) : ZNum.add n 1=ZNum.succ n := by
  apply (zIntInjCF C.g _ _).mp
  rw [zAddCF C,zSuccValue]
  rfl

theorem zBit1 (n:ZNum) : ZNum.add (ZNum.add n n) 1=n.bit1 := by
  rw [zBit0,zAddOne]
  cases n <;> rfl

def pCastZ (a:PosNum) : ZNum := @castPosNum ZNum ⟨ZNum.pos PosNum.one⟩ ⟨ZNum.add⟩ a
theorem pCastZEq : ∀ a:PosNum,pCastZ a=ZNum.pos a
  | .one => rfl
  | .bit0 a => by
    change ZNum.add (pCastZ a) (pCastZ a)=_
    rw [pCastZEq a,zBit0]
    rfl
  | .bit1 a => by
    change ZNum.add (ZNum.add (pCastZ a) (pCastZ a)) 1=_
    rw [pCastZEq a,zBit1]
    rfl

theorem ofIntEq (a:Int) : ofIntClean a=intCastClean a := (intCastEqCF C a).symm

theorem negToZ (n:Nat) : (ofNatClean n).toZNumNeg=ZNum.zNeg (intCastClean (Int.ofNat n)) := by
  apply (zIntInjCF C.g _ _).mp
  rw [← castNegCF C,zToNegVal,ofNatCF C,castToIntCF C]
  rfl

end Peanlib.BinaryCastExtra
