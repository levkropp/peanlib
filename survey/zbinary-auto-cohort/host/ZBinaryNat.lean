import BinarySemantic
import Mathlib.Data.Num.ZNum
namespace Peanlib.BinaryNat
open Peanlib.SignedEncoding

/-- Arithmetic predecessor witness, including the lowest positive number. -/
theorem pPred : ∀ a : PosNum, nVal (PosNum.pred' a)+1=pVal a
  | .one => rfl
  | .bit0 a => by
    have h := pPred a
    unfold PosNum.pred'
    cases he : PosNum.pred' a with
    | zero =>
      rw [he] at h
      change 1=pVal a at h
      change pVal PosNum.one+1=pVal a+pVal a
      rw [←h]
      rfl
    | pos b =>
      rw [he] at h
      change pVal b+1=pVal a at h
      change (pVal b+pVal b+1)+1=pVal a+pVal a
      rw [←h]
      exact (Nat.add_add_add_comm (pVal b) (pVal b) 1 1)
  | .bit1 a => rfl

def zCode : ZNum → Code
  | .zero => natCode 0
  | .pos p => natCode (pVal p)
  | .neg p => rawNeg (natCode (pVal p))
def zVal (z : ZNum) : Int := decode (zCode z)

theorem zNormal (z:ZNum) : Normal (zCode z) := by
  cases z with
  | zero => rfl
  | pos p => exact Nat.mul_zero _
  | neg p => exact Nat.zero_mul _

theorem zCodeInj (x y : ZNum) (h : zCode x=zCode y) : x=y := by
  have hp := congrArg Code.pos h
  have hn := congrArg Code.neg h
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | pos q =>
      change 0=pVal q at hp
      exact False.elim (Nat.not_lt_zero 0 (hp.symm ▸ pPositive q))
    | neg q =>
      change 0=pVal q at hn
      exact False.elim (Nat.not_lt_zero 0 (hn.symm ▸ pPositive q))
  | pos p =>
    cases y with
    | zero =>
      change pVal p=0 at hp
      exact False.elim (Nat.not_lt_zero 0 (hp ▸ pPositive p))
    | pos q => exact congrArg ZNum.pos (pInj p q hp)
    | neg _ =>
      change pVal p=0 at hp
      exact False.elim (Nat.not_lt_zero 0 (hp ▸ pPositive p))
  | neg p =>
    cases y with
    | zero =>
      change pVal p=0 at hn
      exact False.elim (Nat.not_lt_zero 0 (hn ▸ pPositive p))
    | pos _ =>
      change pVal p=0 at hn
      exact False.elim (Nat.not_lt_zero 0 (hn ▸ pPositive p))
    | neg q => exact congrArg ZNum.neg (pInj p q hn)

theorem zInj (x y : ZNum) (h:zVal x=zVal y) : x=y :=
  zCodeInj x y (normal_unique (zNormal x) (zNormal y) ((eqv_iff _ _).mpr h))

theorem zNeg (x : ZNum) : zVal (-x) = -zVal x := by
  cases x with
  | zero => rfl
  | pos p => exact rawNeg_correct (natCode (pVal p))
  | neg p => exact rawNeg_correct (rawNeg (natCode (pVal p)))

theorem zpNat (x : PosNum) : zVal (ZNum.pos x) = (pVal x:Int) := natCode_correct _
theorem znNat (x : PosNum) : zVal (ZNum.neg x) = -(pVal x:Int) := neg_correct _ (natCode_correct _)

theorem toZVal (n : Num) : zVal n.toZNum = (nVal n:Int) := by
  cases n with
  | zero => rfl
  | pos n => exact zpNat n
theorem toZNVal (n : Num) : zVal n.toZNumNeg = -(nVal n:Int) := by
  cases n with
  | zero => rfl
  | pos n => exact znNat n

theorem zBit0 (x:ZNum) : zVal x.bit0 = zVal x+zVal x := by
  refine ((eqv_iff (zCode x.bit0) (rawAdd (zCode x) (zCode x))).mp ?_).trans (rawAdd_correct _ _)
  cases x with
  | zero => rfl
  | pos p =>
    change (pVal p.bit0)+0=0+(pVal p+pVal p)
    rw [pBit0,Nat.add_zero,Nat.zero_add]
  | neg p =>
    change 0+(pVal p+pVal p)=pVal p.bit0+0
    rw [pBit0,Nat.add_zero,Nat.zero_add]

theorem zSucc (x : ZNum) : zVal x.succ = zVal x+1 := by
  refine ((eqv_iff (zCode x.succ) (rawAdd (zCode x) (natCode 1))).mp ?_).trans (add_correct _ _ rfl (natCode_correct 1))
  cases x with
  | zero => rfl
  | pos p =>
    change pVal p.succ+0=0+(pVal p+1)
    rw [pSucc,Nat.add_zero,Nat.zero_add]
  | neg p =>
    have H := pPred p
    change Eqv (zCode (Num.toZNumNeg (PosNum.pred' p))) (rawAdd (zCode (ZNum.neg p)) (natCode 1))
    cases h : PosNum.pred' p with
    | zero =>
      rw [h] at H
      change 1=pVal p at H
      change 0+pVal p=0+1
      rw [←H]
    | pos q =>
      rw [h] at H
      change pVal q+1=pVal p at H
      change 0+(pVal p+0)=pVal q+(0+1)
      rw [Nat.zero_add,Nat.add_zero,H] <;> first | rfl | exact (Nat.zero_add _).symm

theorem zPred (x : ZNum) : zVal x.pred = zVal x + (-1) := by
  refine ((eqv_iff (zCode x.pred) (rawAdd (zCode x) (rawNeg (natCode 1)))).mp ?_).trans (add_correct _ _ rfl (neg_correct _ (natCode_correct 1)))
  cases x with
  | zero => rfl
  | neg p =>
    change 0+(pVal p+1)=pVal p.succ+(0+0)
    rw [pSucc,Nat.zero_add,Nat.add_zero]
  | pos p =>
    have H := pPred p
    change Eqv (zCode (Num.toZNum (PosNum.pred' p))) (rawAdd (zCode (ZNum.pos p)) (rawNeg (natCode 1)))
    cases h : PosNum.pred' p with
    | zero =>
      rw [h] at H
      change 1=pVal p at H
      change 0+(0+1)=0+(pVal p+0)
      rw [←H]
    | pos q =>
      rw [h] at H
      change pVal q+1=pVal p at H
      change pVal q+(0+1)=0+(pVal p+0)
      rw [Nat.zero_add,Nat.add_zero,H] <;> first | rfl | exact (Nat.zero_add _).symm

theorem zBit1 (x:ZNum) : zVal x.bit1 = zVal x+zVal x+1 := by
  let t := rawAdd (rawAdd (zCode x) (zCode x)) (natCode 1)
  refine ((eqv_iff (zCode x.bit1) t).mp ?_).trans (add_correct _ _ (rawAdd_correct _ _) (natCode_correct 1))
  cases x with
  | zero => rfl
  | pos p =>
    change pVal p.bit1+0=0+(pVal p+pVal p+1)
    rw [pBit1,Nat.add_zero,Nat.zero_add]
  | neg p =>
    change Eqv (zCode (ZNum.neg (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1))) t
    have H := pPred p
    cases h : PosNum.pred' p with
    | zero =>
      rw [h] at H
      change 1=pVal p at H
      change 0+(pVal p+pVal p+0)=1+(0+0+1)
      rw [←H]
    | pos q =>
      rw [h] at H
      change pVal q+1=pVal p at H
      change 0+(pVal p+pVal p+0)=pVal q.bit1+(0+0+1)
      rw [Nat.zero_add,Nat.add_zero,pBit1,←H]
      exact (Nat.add_add_add_comm (pVal q) 1 (pVal q) 1)

theorem zBitm1 (x:ZNum) : zVal x.bitm1 = zVal x+zVal x+(-1) := by
  let t := rawAdd (rawAdd (zCode x) (zCode x)) (rawNeg (natCode 1))
  refine ((eqv_iff (zCode x.bitm1) t).mp ?_).trans (add_correct _ _ (rawAdd_correct _ _) (neg_correct _ (natCode_correct 1)))
  cases x with
  | zero => rfl
  | neg p =>
    change 0+(pVal p+pVal p+1)=pVal p.bit1+(0+0+0)
    rw [pBit1,Nat.zero_add,Nat.add_zero]
  | pos p =>
    change Eqv (zCode (ZNum.pos (Num.casesOn (PosNum.pred' p) 1 PosNum.bit1))) t
    have H := pPred p
    cases h : PosNum.pred' p with
    | zero =>
      rw [h] at H
      change 1=pVal p at H
      change 1+(0+0+1)=0+(pVal p+pVal p+0)
      rw [←H]
    | pos q =>
      rw [h] at H
      change pVal q+1=pVal p at H
      change pVal q.bit1+(0+0+1)=0+(pVal p+pVal p+0)
      rw [pBit1,Nat.zero_add,Nat.add_zero,←H]
      rw [Nat.zero_add,Nat.add_zero]
      exact (Nat.add_add_add_comm (pVal q) 1 (pVal q) 1).symm

end Peanlib.BinaryNat
#print axioms Peanlib.BinaryNat.pPred
#print axioms Peanlib.BinaryNat.zNormal
#print axioms Peanlib.BinaryNat.zCodeInj
#print axioms Peanlib.BinaryNat.zInj
#print axioms Peanlib.BinaryNat.zNeg
#print axioms Peanlib.BinaryNat.zpNat
#print axioms Peanlib.BinaryNat.znNat
#print axioms Peanlib.BinaryNat.toZVal
#print axioms Peanlib.BinaryNat.toZNVal
#print axioms Peanlib.BinaryNat.zBit0

#print axioms Peanlib.BinaryNat.zSucc
#print axioms Peanlib.BinaryNat.zPred

#print axioms Peanlib.BinaryNat.zBit1
#print axioms Peanlib.BinaryNat.zBitm1
