import IntParitySupport
import Mathlib.Algebra.Order.Ring.Int
namespace Peanlib.IntParityOrder
open Peanlib.IntParity Peanlib.IntFib Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedCongr
open Peanis.Analysis.Difference
theorem leNatPosCF (a b : Nat) : Int.ofNat a ≤ Int.ofNat b ↔ a≤b := by
  have h := Peanis.Analysis.Difference.le a 0 b 0
  rw [pos,pos,Nat.add_zero,Nat.zero_add] at h
  exact h
theorem leNatNegCF (a n : Nat) : ¬(Int.ofNat a ≤ Int.negSucc n) := by
  have h := Peanis.Analysis.Difference.le a 0 0 (n+1)
  rw [pos,neg,Nat.zero_add] at h
  intro haa
  exact Nat.not_succ_le_zero (a+n) (h.mp haa)
theorem twoLeEven (H:NatParityCert) (m:Int) (h:Even m) : (2:Int)≤m ↔ 0<m := by
  change Int.ofNat 2≤m ↔ Int.ofNat 1≤m
  cases m with
  | ofNat n =>
    cases n with
    | zero =>
      exact ⟨fun k=>False.elim (Nat.not_succ_le_zero 1 ((leNatPosCF _ _).mp k)), fun k=>False.elim (Nat.not_succ_le_zero 0 ((leNatPosCF _ _).mp k))⟩
    | succ n =>
      cases n with
      | zero=>exact False.elim (notEvenOneCF H h)
      | succ n =>
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        have h1 : 1≤n+2 := Nat.succ_le_succ (Nat.zero_le (n+1))
        exact ⟨fun _=>(leNatPosCF _ _).mpr h1,fun _=>(leNatPosCF _ _).mpr h2⟩
  | negSucc n =>
    exact ⟨fun h=>False.elim (leNatNegCF _ _ h),fun h=>False.elim (leNatNegCF _ _ h)⟩
theorem intNegAddCF (a b:Int) : -(a+b)=(-a)+(-b) := by
  let A:=encode a; let B:=encode b
  have eq : rawNeg (rawAdd A B) = rawAdd (rawNeg A) (rawNeg B) := rfl
  calc
    -(a+b) = -decode (rawAdd A B) := congrArg Int.neg (add_correct _ _ (decode_encode a) (decode_encode b)).symm
    _ = decode (rawNeg (rawAdd A B)) := (rawNeg_correct _).symm
    _ = decode (rawAdd (rawNeg A) (rawNeg B)) := congrArg decode eq
    _ = -a + -b := add_correct _ _ (neg_correct _ (decode_encode a)) (neg_correct _ (decode_encode b))
theorem intAddAssocCF (a b c:Int) : (a+b)+c=a+(b+c) := by
  let A:=encode a; let B:=encode b; let C:=encode c
  have h : rawAdd (rawAdd A B) C = rawAdd A (rawAdd B C) := by
    change Code.mk ((A.pos+B.pos)+C.pos) ((A.neg+B.neg)+C.neg) = Code.mk (A.pos+(B.pos+C.pos)) (A.neg+(B.neg+C.neg))
    exact congrArg₂ Code.mk (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  exact (add_correct _ _ (add_correct _ _ (decode_encode a) (decode_encode b)) (decode_encode c)).symm.trans ((congrArg decode h).trans (add_correct _ _ (decode_encode a) (add_correct _ _ (decode_encode b) (decode_encode c))))
theorem shiftSubCF (m n k:Int) : m+k≤n ↔ k≤n-m := by
  change Int.NonNeg (n + -(m+k)) ↔ Int.NonNeg ((n+-m)+-k)
  rw [intNegAddCF, intAddAssocCF]
theorem addTwoLeEven (H:NatParityCert) (m n:Int) (h:Even (n-m)) : m+2≤n ↔ m<n := by
  change m+2≤n ↔ m+1≤n
  exact (shiftSubCF m n 2).trans ((twoLeEven H (n-m) h).trans ((shiftSubCF m n 1).symm))
end Peanlib.IntParityOrder
#print axioms Peanlib.IntParityOrder.twoLeEven
#print axioms Peanlib.IntParityOrder.addTwoLeEven
