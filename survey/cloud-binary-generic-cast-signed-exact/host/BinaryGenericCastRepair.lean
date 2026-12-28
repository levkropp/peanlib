import BinaryGenericCastPort
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Int.Defs
namespace Peanlib.BinaryGenericCastRepair
open Peanlib.BinaryGenericCast Peanlib.BinaryNat Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedQuad.Difference
universe u
set_option linter.unusedSectionVars false
-- This direct projection was independently verified in the 16 clean signed
-- centrality originals: the derived SubtractionMonoid path used propext.
local instance cleanNeg {R : Type u} [g : AddGroupWithOne R] : Neg R :=
  g.toAddGroup.toSubNegMonoid.toNeg
local instance cleanZero {R : Type u} [g : AddGroupWithOne R] : Zero R :=
  g.toAddMonoidWithOne.toAddMonoid.toAddZeroClass.toZero
local instance cleanSub {R : Type u} [g : AddGroupWithOne R] : Sub R :=
  g.toAddGroup.toSubNegMonoid.toSub
local instance cleanZSMul {R : Type u} [g : AddGroupWithOne R] : ZSMul R :=
  g.toAddGroup.toSubNegMonoid.toZSMul

theorem negSuccCF {R : Type u} [AddGroupWithOne R] (n : Nat) :
    ((Int.negSucc n : Int) : R) = -(Nat.cast n.succ : R) := AddGroupWithOne.intCast_negSucc n

theorem nAdd {R : Type u} [AddMonoidWithOne R] (m n : Nat) :
    ((m+n : Nat) : R) = (m : R)+n := by
  exact nAddCast m n

theorem natSubAddCF {m n : Nat} (h : m ≤ n) : n-m+m=n := by
  induction m generalizing n with
  | zero => rw [Nat.sub_zero,Nat.add_zero]
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,ih (Nat.le_of_succ_le_succ h)]

theorem nSub {R : Type u} [AddGroupWithOne R] {m n : Nat} (h : m ≤ n) :
    ((n-m : Nat) : R) = (n : R)-m := by
  have e : ((n-m : Nat) : R)+(m : R)=(n : R) := (nAdd (n-m) m).symm.trans (congrArg (Nat.cast : Nat→R) (natSubAddCF h))
  calc
    ((n-m : Nat) : R) = (((n-m : Nat) : R)+(m : R))+(-(m : R)) := (add_neg_cancel_right _ _).symm
    _ = (n : R)+(-(m : R)) := congrArg (fun y : R => y+(-(m : R))) e
    _ = (n : R)-m := (sub_eq_add_neg _ _).symm

theorem nPred {R : Type u} [AddGroupWithOne R] : ∀ {n : Nat}, 0<n →
    ((n-1 : Nat) : R) = (n : R)-1 := by
  intro n h
  exact (nSub (show 1≤n from h)).trans (congrArg (fun x : R => (n : R)-x) Nat.cast_one)

theorem natSubZeroCF {m n : Nat} (h : m≤n) : m-n=0 := by
  induction m generalizing n with
  | zero => exact Nat.zero_sub _
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n => rw [Nat.succ_sub_succ_eq_sub,ih (Nat.le_of_succ_le_succ h)]

theorem ofNatCF {R : Type u} [AddGroupWithOne R] (n : Nat) :
    ((Int.ofNat n : Int) : R) = (n : R) := AddGroupWithOne.intCast_ofNat n

section Add
variable {R : Type u} [AddGroupWithOne R]
theorem iSubNatNat (m n : Nat) : ((Int.subNatNat m n : Int) : R) = (m : R)-n := by
  unfold Int.subNatNat
  cases e : n-m with
  | zero =>
    rw [ofNatCF]
    exact nSub (R:=R) (Nat.le_of_sub_eq_zero e)
  | succ k =>
    have lt : m<n := by
      cases Nat.lt_or_ge m n with
      | inl h => exact h
      | inr h => exact False.elim ((fun (hh : Nat.succ k = 0) => nomatch hh) (e.symm.trans (natSubZeroCF h)))
    rw [negSuccCF]
    change -(Nat.cast (k+1) : R) = (m : R)-n
    rw [← e, nSub (R:=R) (Nat.le_of_lt lt),sub_eq_add_neg,neg_add_rev,neg_neg,←sub_eq_add_neg]

theorem castPosNegComm (m n : Nat) : (n : R)-(m : R) = -(m : R)+(n : R) := by
  have e : (n : R)+(m : R)=(m : R)+(n : R) :=
    (nAdd n m).symm.trans ((congrArg (Nat.cast : Nat→R) (Nat.add_comm n m)).trans (nAdd m n))
  have h1 : ((n : R)-(m : R))+(m : R)=(n : R) := by
    rw [sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero]
  have h2 : (-(m : R)+(n : R))+(m : R)=(n : R) := by
    rw [add_assoc,e,←add_assoc,neg_add_cancel,zero_add]
  have h := congrArg (fun x : R => x + -(m : R)) (h1.trans h2.symm)
  rw [add_neg_cancel_right, add_neg_cancel_right] at h
  exact h

theorem iAdd : ∀ m n : Int, ((m+n : Int) : R) = (m : R)+n
  | (m : Nat), (n : Nat) => by
    change ((Int.ofNat (m+n) : Int) : R) = ((Int.ofNat m : Int):R)+((Int.ofNat n : Int):R)
    rw [ofNatCF,ofNatCF,ofNatCF]
    exact nAdd m n
  | (m : Nat), Int.negSucc n => by
    rw [Int.ofNat_add_negSucc,iSubNatNat,Int.cast_natCast,negSuccCF,sub_eq_add_neg]
  | Int.negSucc m, (n : Nat) => by
    rw [Int.negSucc_add_ofNat,iSubNatNat,Int.cast_natCast,negSuccCF]
    exact castPosNegComm m.succ n
  | Int.negSucc m, Int.negSucc n => by
    rw [Int.negSucc_add_negSucc,negSuccCF,negSuccCF,negSuccCF,←neg_add_rev,←nAdd]
    have e : (m+n+1+1 : Nat)=n+1+(m+1) := by
      calc
        m+n+1+1 = n+m+1+1 := congrArg (fun t : Nat => t+1+1) (Nat.add_comm m n)
        _ = (n+(m+1))+1 := congrArg (fun t : Nat => t+1) (Nat.add_assoc n m 1)
        _ = n+(m+1+1) := Nat.add_assoc n (m+1) 1
        _ = n+(1+(m+1)) := congrArg (Nat.add n) (Nat.add_comm (m+1) 1)
        _ = n+1+(m+1) := (Nat.add_assoc n 1 (m+1)).symm
    exact congrArg (fun k : Nat => -(Nat.cast k : R)) e

theorem iZero : ((Int.ofNat 0 : Int) : R)=0 :=
  (AddGroupWithOne.intCast_ofNat 0).trans Nat.cast_zero

theorem iNeg : ∀ n : Int, ((-n : Int) : R)=-(n:R)
  | Int.ofNat 0 => by
    change ((Int.ofNat 0 : Int):R)= -((Int.ofNat 0 : Int):R)
    rw [iZero]
    have e := neg_add_cancel (0 : R)
    rw [add_zero] at e
    exact e.symm
  | Int.ofNat (n+1) => by
    change ((Int.negSucc n : Int):R) = -((Int.ofNat (n+1):Int):R)
    rw [negSuccCF,ofNatCF]
  | Int.negSucc n => by rw [Int.neg_negSucc,Int.cast_natCast,negSuccCF,neg_neg]

theorem iSub (m n : Int) : ((m-n : Int) : R) = (m : R)-n := by
  rw [Int.sub_eq_add_neg,iAdd,iNeg,←sub_eq_add_neg]

theorem evenInt {n : Int} (h : Even n) : Even (n : R) := by
  obtain ⟨k,e⟩ := h
  refine ⟨(k : R),?_⟩
  rw [e]; exact iAdd k k

end Add

section Mul
variable {α : Type u} [NonAssocRing α]
theorem nMul (m n : Nat) : ((m*n : Nat) : α) = (m : α)*n := by
  exact nMulCast m n

theorem iMul : ∀ m n : Int, ((m*n : Int) : α) = (m : α)*n
  | (m : Nat), (n : Nat) => by
    rw [Int.ofNat_mul_ofNat,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast]
    exact nMul m n
  | (m : Nat), Int.negSucc n => by
    rw [Int.ofNat_mul_negSucc,iNeg,Int.cast_natCast,Int.cast_natCast,negSuccCF,nMul,mul_neg]
  | Int.negSucc m, (n : Nat) => by
    rw [Int.negSucc_mul_ofNat,iNeg,Int.cast_natCast,negSuccCF,Int.cast_natCast,nMul,neg_mul]
  | Int.negSucc m, Int.negSucc n => by
    rw [Int.negSucc_mul_negSucc,Int.ofNat_mul_ofNat,Int.cast_natCast,negSuccCF,negSuccCF,nMul,neg_mul,mul_neg,neg_neg]
end Mul


theorem numCastInt {R : Type u} [AddGroupWithOne R] (n : Num) :
    ((n:Int):R)=castNum n := by
  cases n with
  | zero => exact iZero
  | pos p => exact posCastInt p

theorem numCastBit0 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit0:R)=2*castNum n := by
  rw [←numCastNat,nBit0,←C.double,nMulCast,numCastNat]
  rfl

theorem numCastBit1 {R : Type u} [NonAssocSemiring R] (n : Num) :
    (castNum n.bit1:R)=2*castNum n+1 := by
  rw [←numCastNat,nBit1,←C.double,Nat.cast_succ,nMulCast,numCastNat]
  rfl

theorem zCastInt {R : Type u} [g : AddGroupWithOne R] : ∀ n : ZNum,
    (zInt n:R)=castZNum n := by
  intro n;cases n with
  | zero => exact iZero
  | pos p => exact posCastInt p
  | neg p =>
    change ((-pInt p:Int):R)=-(castPosNum p:R)
    rw [iNeg,posCastInt]

theorem pSubCast {R : Type u} [AddGroupWithOne R] : ∀ m n : PosNum,
    (castZNum (m.sub' n):R)=castPosNum m-castPosNum n := by
  intro m n
  rw [←zCastInt]
  have h := zSubVal C.g (.pos m) (.pos n)
  change zInt (m.sub' n)=value (pVal m) (pVal n) at h
  rw [h,as_sub,iSub,Int.cast_natCast,Int.cast_natCast,posCastNat,posCastNat]

theorem nSubCast {R : Type u} [AddGroupWithOne R] : ∀ m n : Num,
    (castZNum (m.sub' n):R)=castNum m-castNum n := by
  intro m n;rw [←zCastInt,zSubVal C.g,as_sub,iSub,Int.cast_natCast,Int.cast_natCast,numCastNat,numCastNat]

theorem zCastAdd {R : Type u} [AddGroupWithOne R] : ∀ m n : ZNum,
    (castZNum (m+n):R)=castZNum m+castZNum n := by
  intro m n;change (castZNum (ZNum.add m n):R)=_;rw [←zCastInt,zAddCF C,iAdd,zCastInt,zCastInt]


theorem zCastMul {R : Type u} [NonAssocRing R] (m n : ZNum) :
    (castZNum (m*n):R)=castZNum m*castZNum n := by
  change (castZNum (ZNum.mul m n):R)=_;rw [←zCastInt,zMulCF C,iMul,zCastInt,zCastInt]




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


end Peanlib.BinaryGenericCastRepair
