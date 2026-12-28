-- Independently stock-checked binary cast candidates; only listed exact source gates receive coverage.
import BinaryCastCert
import Mathlib.Data.Num.ZNum
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Algebra.Order.Ring.Cast
namespace Peanlib.BinaryGenericCast
open Peanlib.BinaryNat Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryCompare
open Peanlib.CheckedBinaryGcd Peanlib.CheckedQuad.Difference
universe u
abbrev C : CastCert := Peanlib.CheckedQuadPort.binaryCastCert
set_option maxHeartbeats 0
-- Full supplied generic carrier Nat cast arithmetic, then the actual
-- formerly verified binary code graph is used in every source proof.
theorem nAddCast {R : Type u} [AddMonoidWithOne R] (a b : Nat) :
    ((a+b:Nat):R)=(a:R)+b := by
  induction b with
  | zero => rw [Nat.add_zero,Nat.cast_zero,add_zero]
  | succ b ih => rw [Nat.add_succ,Nat.cast_succ,ih,Nat.cast_succ,add_assoc]
theorem nMulCast {R : Type u} [NonAssocSemiring R] (a b : Nat) :
    ((a*b:Nat):R)=(a:R)*b := by
  induction b with
  | zero => rw [Nat.mul_zero,Nat.cast_zero,mul_zero]
  | succ b ih => rw [Nat.mul_succ,nAddCast,ih,Nat.cast_succ,mul_add,mul_one]
-- Certified positive radix magnitude gives the strictly smaller child
-- for the bounded strong induction; no unchecked unrestricted encoding.
theorem posCastNat {R : Type u} [AddMonoidWithOne R] : ∀ p : PosNum,
    (pVal p:R)=castPosNum p := by
  have step : ∀ n : Nat, (∀ k<n, ∀ p : PosNum, pVal p=k →
    (pVal p:R)=castPosNum p) → ∀ p : PosNum, pVal p=n →
    (pVal p:R)=castPosNum p := by
    intro n ih p e
    cases p with
    | one => exact Nat.cast_one
    | bit0 p =>
      have dec : pVal p<n := by
        rw [←e]
        change pVal p<pVal p+pVal p
        exact Nat.lt_add_of_pos_right (pPosCF C p)
      have h := ih _ dec p rfl
      change ((pVal p+pVal p:Nat):R)=castPosNum p+castPosNum p
      rw [nAddCast,h]
    | bit1 p =>
      have dec : pVal p<n := by
        rw [←e]
        change pVal p<pVal p+pVal p+1
        exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
      have h := ih _ dec p rfl
      change ((pVal p+pVal p+1:Nat):R)=castPosNum p+castPosNum p+1
      rw [nAddCast,nAddCast,h,Nat.cast_one]
  intro p
  exact Nat.strongRecOn (motive := fun n => ∀ p : PosNum, pVal p=n → (pVal p:R)=castPosNum p) (pVal p) step p rfl
theorem numCastNat {R : Type u} [AddMonoidWithOne R] : ∀ n : Num,
    (nVal n:R)=castNum n := by
  intro n;cases n with
  | zero => exact Nat.cast_zero
  | pos p => exact posCastNat p
theorem posCastInt {R : Type u} [AddGroupWithOne R] (p : PosNum) :
    (pInt p:R)=castPosNum p := by
  rw [pIntVal];exact (Int.cast_natCast _).trans (posCastNat p)
theorem numCastInt {R : Type u} [AddGroupWithOne R] (n : Num) :
    ((n:Int):R)=castNum n := by
  cases n with
  | zero => exact Int.cast_zero
  | pos p => exact posCastInt p
theorem numFromNatCast {R : Type u} [AddMonoidWithOne R] (n : Nat) :
    (castNum (ofNatClean n):R)=n := by
  rw [←numCastNat,ofNatCF C]
theorem posCastAdd {R : Type u} [AddMonoidWithOne R] (m n : PosNum) :
    (castPosNum (m+n):R)=castPosNum m+castPosNum n := by
  rw [←posCastNat,pAddCF C,nAddCast,posCastNat,posCastNat]
theorem posCastSucc {R : Type u} [AddMonoidWithOne R] (n : PosNum) :
    (castPosNum n.succ:R)=castPosNum n+1 := by
  rw [←posCastNat,pSuccCF C,Nat.cast_succ,posCastNat]
theorem posCastInj {R : Type u} [AddMonoidWithOne R] [CharZero R] {m n : PosNum} :
    (castPosNum m:R)=castPosNum n ↔ m=n := by
  rw [←posCastNat m,←posCastNat n]
  exact ⟨fun h=>(pEqNatCF C _ _).mp (CharZero.cast_injective h),fun h=>congrArg _ ((pEqNatCF C _ _).mpr h)⟩
theorem posCastMul {R : Type u} [NonAssocSemiring R] (m n : PosNum) :
    (castPosNum (m*n):R)=castPosNum m*castPosNum n := by
  rw [←posCastNat,pMulCF C,nMulCast,posCastNat,posCastNat]
theorem numCastSuccPrime {R : Type u} [AddMonoidWithOne R] (n : Num) :
    (castPosNum n.succ':R)=castNum n+1 := by
  rw [←posCastNat,nSuccPCF C,Nat.cast_succ,numCastNat]
theorem numCastSucc {R : Type u} [AddMonoidWithOne R] (n : Num) :
    (castNum n.succ:R)=castNum n+1 := by
  rw [←numCastNat,nSuccCF C,Nat.cast_succ,numCastNat]
theorem numCastAdd {R : Type u} [AddMonoidWithOne R] (m n : Num) :
    (castNum (m+n):R)=castNum m+castNum n := by
  change (castNum (Num.add m n):R)=_;rw [←numCastNat,nAddCF C,nAddCast,numCastNat,numCastNat]
theorem numCastBit0 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit0:R)=2*castNum n := by
  rw [←numCastNat,nBit0,←C.double,nMulCast,numCastNat]
  rfl
theorem numCastBit1 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit1:R)=2*castNum n+1 := by
  rw [←numCastNat,nBit1,←C.double,Nat.cast_succ,nMulCast,numCastNat]
  rfl
theorem numCastMul {R : Type u} [NonAssocSemiring R] : ∀ m n : Num,
    (castNum (m*n):R)=castNum m*castNum n := by
  intro m n; change (castNum (Num.mul m n):R)=_;rw [←numCastNat,nMulCF C,nMulCast,numCastNat,numCastNat]
theorem numCastOfZNum {R : Type u} [AddMonoidWithOne R] (n : ZNum) :
    (castNum (ofZClean n):R)=Int.toNat (zInt n) := by
  rw [←numCastNat,ofZNumCF C]

-- Signed casts use original generic AddGroupWithOne, not additive
-- commutativity of the entire supplied carrier.
theorem zCastInt {R : Type u} [g : AddGroupWithOne R] : ∀ n : ZNum,
    (zInt n:R)=castZNum n := by
  intro n;cases n with
  | zero => exact Int.cast_zero
  | pos p => exact posCastInt p
  | neg p =>
    change ((-pInt p:Int):R)=-(castPosNum p:R)
    rw [Int.cast_neg,posCastInt]
theorem pSubCast {R : Type u} [AddGroupWithOne R] : ∀ m n : PosNum,
    (castZNum (m.sub' n):R)=castPosNum m-castPosNum n := by
  intro m n
  rw [←zCastInt]
  have h := zSubVal C.g (.pos m) (.pos n)
  change zInt (m.sub' n)=value (pVal m) (pVal n) at h
  rw [h,as_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,posCastNat,posCastNat]
theorem nSubCast {R : Type u} [AddGroupWithOne R] : ∀ m n : Num,
    (castZNum (m.sub' n):R)=castNum m-castNum n := by
  intro m n;rw [←zCastInt,zSubVal C.g,as_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,numCastNat,numCastNat]
theorem zCastAdd {R : Type u} [AddGroupWithOne R] : ∀ m n : ZNum,
    (castZNum (m+n):R)=castZNum m+castZNum n := by
  intro m n;change (castZNum (ZNum.add m n):R)=_;rw [←zCastInt,zAddCF C,Int.cast_add,zCastInt,zCastInt]

theorem zCastMul {R : Type u} [NonAssocRing R] (m n : ZNum) :
    (castZNum (m*n):R)=castZNum m*castZNum n := by
  change (castZNum (ZNum.mul m n):R)=_;rw [←zCastInt,zMulCF C,Int.cast_mul,zCastInt,zCastInt]



theorem zCastSub {R : Type u} [AddCommGroupWithOne R] (m n : ZNum) :
    (castZNum (m-n):R)=castZNum m-castZNum n := by
  change (castZNum (ZNum.add m (ZNum.zNeg n)):R)=_
  rw [show ZNum.add m (ZNum.zNeg n)=m+ZNum.zNeg n from rfl,zCastAdd,sub_eq_add_neg]
  cases n <;> simp only [castZNum,ZNum.zNeg,neg_zero,neg_neg]
theorem zFromIntCast {R : Type u} [AddGroupWithOne R] (n : Int) :
    (castZNum (intCastClean n):R)=n := by
  rw [←zCastInt,castToIntCF C]
theorem zFromNatCast {R : Type u} [AddGroupWithOne R] (n : Nat) :
    (castZNum (intCastClean (n:Int)):R)=n := by
  rw [zFromIntCast,Int.cast_natCast]

-- Full original ordered target carrier types, with concrete binary code
-- comparison preserved through actual checked C.g.cmp.
theorem posOneLe {R : Type u} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] (n : PosNum) :
    (1:R)≤castPosNum n := by
  rw [←posCastNat,←Nat.cast_one]
  exact Nat.cast_le.mpr (pPosCF C n)
theorem posPositive {R : Type u} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] (n : PosNum) :
    (0:R)<castPosNum n := lt_of_lt_of_le zero_lt_one (posOneLe n)
theorem posCastLt {R : Type u} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {m n : PosNum} :
    (castPosNum m:R)<castPosNum n ↔ pLt m n := by
  rw [←posCastNat m,←posCastNat n]
  exact Nat.cast_lt.trans (pLtCF C.g.cmp m n)
theorem posCastLe {R : Type u} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {m n : PosNum} :
    (castPosNum m:R)≤castPosNum n ↔ pLe m n := by
  rw [←posCastNat m,←posCastNat n]
  exact Nat.cast_le.trans (pLeCF C.g.cmp m n)
theorem numCastLt {R : Type u} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {m n : Num} :
    (castNum m:R)<castNum n ↔ nLt m n := by
  rw [←numCastNat m,←numCastNat n]
  exact Nat.cast_lt.trans (nLtCF C.g.cmp m n)
theorem numCastLe {R : Type u} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] {m n : Num} :
    (castNum m:R)≤castNum n ↔ nLe m n := by
  rw [←numCastNat m,←numCastNat n]
  exact Nat.cast_le.trans (nLeCF C.g.cmp m n)
theorem numCastInj {R : Type u} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {m n : Num} :
    (castNum m:R)=castNum n ↔ m=n := by
  rw [←numCastNat m,←numCastNat n]
  exact Nat.cast_inj.trans (nEqNatCF C m n)
theorem zCastLt {R : Type u} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] {m n : ZNum} :
    (castZNum m:R)<castZNum n ↔ zLt m n := by
  rw [←zCastInt m,←zCastInt n]
  exact Int.cast_lt.trans (zLtCF C.g.cmp m n)
theorem zCastLe {R : Type u} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {m n : ZNum} :
    (castZNum m:R)≤castZNum n ↔ zLe m n := by
  rw [←zCastInt m,←zCastInt n]
  exact Int.cast_le.trans (zLeCF C.g.cmp m n)
theorem zCastInj {R : Type u} [Ring R] [PartialOrder R] [IsStrictOrderedRing R] {m n : ZNum} :
    (castZNum m:R)=castZNum n ↔ m=n := by
  rw [←zCastInt m,←zCastInt n]
  exact Int.cast_inj.trans (zIntInjCF C.g m n)
end Peanlib.BinaryGenericCast
