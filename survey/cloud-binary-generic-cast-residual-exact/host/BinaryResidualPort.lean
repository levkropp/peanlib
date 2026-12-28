import BinaryGenericCastRepair
namespace Peanlib.BinaryResidual
open Peanlib.BinaryGenericCast Peanlib.BinaryGenericCastRepair Peanlib.BinaryNat Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryDiv Peanlib.CheckedQuad.Difference
universe u
set_option maxHeartbeats 0
local instance cleanNeg {R:Type u} [g:AddGroupWithOne R] : Neg R := g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R:Type u} [g:AddGroupWithOne R] : Zero R := g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance cleanSub {R:Type u} [g:AddGroupWithOne R] : Sub R := g.toAddGroup.toSubNegMonoid.toSub
def nInt : Num→Int
 | .zero => Int.ofNat 0
 | .pos p => pInt p
theorem numCastInt {R : Type u} [AddGroupWithOne R] (n : Num) :
    (nInt n:R)=castNum n := by
  cases n with
  | zero => exact iZero
  | pos p => exact posCastInt p
theorem numCastBit0 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit0:R)=(Nat.cast 2:R)*castNum n := by
  rw [←numCastNat,nBit0,←C.double,nMulCast,numCastNat]
theorem numCastBit1 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit1:R)=(Nat.cast 2:R)*castNum n+1 := by
  rw [←numCastNat,nBit1,←C.double]
  change (((2*nVal n).succ:Nat):R)=_
  rw [Nat.cast_succ,nMulCast,numCastNat]
theorem zSuccVal (z:ZNum) : zInt z.succ=zInt z+Int.ofNat 1 := by
  cases z with
  | zero => rfl
  | pos p =>
    change zInt (.pos p.succ)=zInt (.pos p)+Int.ofNat 1
    rw [zPosVal,zPosVal,pSuccCF C]
    rfl
  | neg p =>
    change zInt (PosNum.pred' p).toZNumNeg=zInt (.neg p)+Int.ofNat 1
    rw [zToNegVal,zNegVal C.g]
    cases nVal (PosNum.pred' p) <;> rfl
theorem zCastSucc {R:Type u} [AddGroupWithOne R] (z:ZNum) : (castZNum z.succ:R)=castZNum z+1 := by
  rw [←Peanlib.BinaryGenericCastRepair.zCastInt,zSuccVal,iAdd,Peanlib.BinaryGenericCastRepair.ofNatCF,Peanlib.BinaryGenericCastRepair.zCastInt,Nat.cast_one]
theorem zShift0 (z:ZNum) : zInt z.bit0=zInt z+zInt z := by
  rw [zIntVal,zIntVal,←Peanlib.CheckedQuad.Difference.add]
  apply (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr
  have h := C.g.bin.shift (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) 0 0 _ _ (Nat.add_comm _ _) (shift0 z)
  rw [Nat.add_zero,Nat.add_zero] at h
  exact (Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _))
theorem zShift1 (z:ZNum) : zInt z.bit1=zInt z+zInt z+Int.ofNat 1 := by
  rw [zIntVal,zIntVal,←Peanlib.CheckedQuad.Difference.add,←pos 1,←Peanlib.CheckedQuad.Difference.add]
  apply (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr
  have h := C.g.bin.shift (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) 1 0 _ _ (Nat.add_comm _ _) (shift1 z)
  exact (Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _))
theorem zShiftM1 (z:ZNum) : zInt z.bitm1=zInt z+zInt z+Int.negSucc 0 := by
  rw [zIntVal,zIntVal,←Peanlib.CheckedQuad.Difference.add,←neg 0,←Peanlib.CheckedQuad.Difference.add]
  apply (Peanlib.CheckedQuad.Difference.eq _ _ _ _).mpr
  have h := C.g.bin.shift (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) (Peanlib.CheckedBinaryCompare.zP z) (Peanlib.CheckedBinaryCompare.zN z) 0 1 _ _ (Nat.add_comm _ _) (shiftM1 z)
  exact (Nat.add_comm _ _).trans (h.symm.trans (Nat.add_comm _ _))
theorem zCastBit0 {R:Type u} [AddGroupWithOne R] (z:ZNum) : (castZNum z.bit0:R)=castZNum z+castZNum z := by
  rw [←Peanlib.BinaryGenericCastRepair.zCastInt,zShift0,iAdd,Peanlib.BinaryGenericCastRepair.zCastInt]
theorem zCastBit1 {R:Type u} [AddGroupWithOne R] (z:ZNum) : (castZNum z.bit1:R)=castZNum z+castZNum z+1 := by
  rw [←Peanlib.BinaryGenericCastRepair.zCastInt,zShift1,iAdd,iAdd,Peanlib.BinaryGenericCastRepair.zCastInt,Peanlib.BinaryGenericCastRepair.ofNatCF,Nat.cast_one]
theorem zCastBitm1 {R:Type u} [AddGroupWithOne R] (z:ZNum) : (castZNum z.bitm1:R)=castZNum z+castZNum z-1 := by
  rw [←Peanlib.BinaryGenericCastRepair.zCastInt,zShiftM1,iAdd,iAdd,Peanlib.BinaryGenericCastRepair.zCastInt,negSuccCF,Nat.cast_one,←sub_eq_add_neg]
theorem zCastSub {R:Type u} [g:AddCommGroupWithOne R] (m n:ZNum) :
    (castZNum (ZNum.add m (ZNum.zNeg n)):R)=castZNum m-castZNum n := by
  rw [show ZNum.add m (ZNum.zNeg n)=m+ZNum.zNeg n from rfl,Peanlib.BinaryGenericCastRepair.zCastAdd,sub_eq_add_neg]
  have e : (castZNum (ZNum.zNeg n):R)=-(castZNum n:R) := by
    cases n with
    | zero => exact (neg_zero).symm
    | pos p => rfl
    | neg p => exact (neg_neg _).symm
  rw [e]
end Peanlib.BinaryResidual
