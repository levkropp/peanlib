import BinaryNat
import IntAutoSemantic

namespace Peanlib.BinaryNat
open Peanlib.SignedEncoding

theorem natAddVal {x y a b : Nat} (h : x=a) (k : y=b) : x+y=a+b :=
  (congrArg (fun t => t+y) h).trans (congrArg (fun t => a+t) k)
theorem natMulVal {x y a b : Nat} (h : x=a) (k : y=b) : x*y=a*b :=
  (congrArg (fun t => t*y) h).trans (congrArg (fun t => a*t) k)
theorem natSuccVal {x a : Nat} (h : x=a) : x.succ=a.succ :=
  congrArg Nat.succ h
theorem pAddVal (x y : PosNum) {a b : Nat} (h : pVal x=a) (k : pVal y=b) :
    pVal (x+y)=a+b := (pAdd x y).trans (natAddVal h k)
theorem pMulVal (x y : PosNum) {a b : Nat} (h : pVal x=a) (k : pVal y=b) :
    pVal (x*y)=a*b := (pMul x y).trans (natMulVal h k)
theorem pSuccVal (x : PosNum) {a : Nat} (h : pVal x=a) :
    pVal (PosNum.succ x)=a+1 := (pSucc x).trans (congrArg (fun t=>t+1) h)
theorem pBit0Val (x : PosNum) {a : Nat} (h : pVal x=a) :
    pVal (PosNum.bit0 x)=a+a := congrArg (fun t=>t+t) h
theorem pBit1Val (x : PosNum) {a : Nat} (h : pVal x=a) :
    pVal (PosNum.bit1 x)=a+a+1 := congrArg (fun t=>t+t+1) h
theorem nAddVal (x y : Num) {a b : Nat} (h : nVal x=a) (k : nVal y=b) :
    nVal (Num.add x y)=a+b := (nAdd x y).trans (natAddVal h k)
theorem nMulVal (x y : Num) {a b : Nat} (h : nVal x=a) (k : nVal y=b) :
    nVal (Num.mul x y)=a*b := (nMul x y).trans (natMulVal h k)
theorem nSuccVal (x : Num) {a : Nat} (h : nVal x=a) :
    nVal (Num.succ x)=a+1 := (nSucc x).trans (congrArg (fun t=>t+1) h)
theorem nSucc'Val (x : Num) {a : Nat} (h : nVal x=a) :
    pVal (Num.succ' x)=a+1 := (nSucc' x).trans (congrArg (fun t=>t+1) h)
theorem nBit0Val (x : Num) {a : Nat} (h : nVal x=a) :
    nVal (Num.bit0 x)=a+a := (nBit0 x).trans (congrArg (fun t=>t+t) h)
theorem nBit1Val (x : Num) {a : Nat} (h : nVal x=a) :
    nVal (Num.bit1 x)=a+a+1 := (nBit1 x).trans (congrArg (fun t=>t+t+1) h)
theorem pCastNumVal' (x : PosNum) {a : Nat} (h : pVal x=a) :
    nVal (@castPosNum Num _ _ x)=a := (pCastNumVal x).trans h
theorem nCastVal (x : Num) {a : Nat} (h : nVal x=a) :
    @castNum Nat Nat.instOne instAddNat ⟨0⟩ x=a :=
  (nCastCorrect x).trans h

theorem eqP (x y : PosNum) {a b : Nat} (h : pVal x=a) (k : pVal y=b) :
    a=b ↔ x=y :=
  ⟨fun e => pInj x y (h.trans (e.trans k.symm)),
    fun e => h.symm.trans ((congrArg pVal e).trans k)⟩
theorem eqN (x y : Num) {a b : Nat} (h : nVal x=a) (k : nVal y=b) :
    a=b ↔ x=y :=
  ⟨fun e => nInj x y (h.trans (e.trans k.symm)),
    fun e => h.symm.trans ((congrArg nVal e).trans k)⟩
theorem eqNat (x y : Nat) {a b : Nat} (h : x=a) (k : y=b) :
    a=b ↔ x=y :=
  ⟨fun e => h.trans (e.trans k.symm),fun e => h.symm.trans (e.trans k)⟩
theorem leNat (x y : Nat) {a b : Nat} (h : x=a) (k : y=b) :
    (¬∀ w : Nat, a+w=b → False) ↔ x≤y := by
  refine (negLeIff a b).trans ?_
  constructor
  · intro H; rw [h,k]; exact H
  · intro H; rw [←h,←k]; exact H
theorem ltNat (x y : Nat) {a b : Nat} (h : x=a) (k : y=b) :
    (¬∀ w : Nat, a.succ+w=b → False) ↔ x<y := by
  refine (negLeIff a.succ b).trans ?_
  constructor
  · intro H; rw [h,k]; exact H
  · intro H; rw [←h,←k]; exact H

end Peanlib.BinaryNat

