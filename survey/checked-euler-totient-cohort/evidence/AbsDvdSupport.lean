import IntMagnitudeBridge
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr

theorem natAbsNegOfNatCF (a:Nat) : (-(a:Int)).natAbs=a := by
  cases a <;> rfl

theorem natAbsMulCF (a b:Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b =>
      change (-(Int.ofNat (a*(b+1)))).natAbs=a*(b+1)
      exact natAbsNegOfNatCF _
  | negSucc a =>
    cases b with
    | ofNat b =>
      change (-(Int.ofNat ((a+1)*b))).natAbs=(a+1)*b
      exact natAbsNegOfNatCF _
    | negSucc b => rfl

theorem natAbsZeroCF (a:Int) : a.natAbs=0 ↔ a=0 := by
  cases a with
  | ofNat a =>
    exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc a =>
    exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>False.elim (Int.noConfusion h)⟩

theorem castLeAbsCF (a b:Nat) : a≤b ↔ (a:Int)≤(b:Int) := by
  have H := le_iff (natCode a) (natCode b)
  rw [natCode_correct,natCode_correct] at H
  change (a+0≤0+b) ↔ _ at H
  rw [Nat.add_zero,Nat.zero_add] at H
  exact H

theorem addSubCancelCF (b c:Int) : b+c-b=c := by
  let B:=encode b;let C:=encode c
  have sem := add_correct (rawAdd B C) (rawNeg B) (add_correct _ _ (decode_encode b) (decode_encode c)) (neg_correct _ (decode_encode b))
  apply sem.symm.trans
  refine ((eqv_iff _ _).mp ?_).trans (decode_encode c)
  change ((B.pos+C.pos)+B.neg)+C.neg=((B.neg+C.neg)+B.pos)+C.pos
  calc
    _ = (B.pos+C.pos)+(B.neg+C.neg) := Nat.add_assoc _ _ _
    _ = (B.pos+B.neg)+(C.pos+C.neg) := Nat.add_add_add_comm _ _ _ _
    _ = (B.neg+B.pos)+(C.neg+C.pos) := (congrArg (fun x=>x+(C.pos+C.neg)) (Nat.add_comm _ _)).trans (congrArg (fun x=>(B.neg+B.pos)+x) (Nat.add_comm _ _))
    _ = (B.neg+C.neg)+(B.pos+C.pos) := Nat.add_add_add_comm _ _ _ _
    _ = _ := (Nat.add_assoc _ _ _).symm

theorem subZeroEqCF {a b:Int} (h:a-b=0) : a=b := by
  let A:=encode a;let B:=encode b
  have e:=add_correct A (rawNeg B) (decode_encode a) (neg_correct _ (decode_encode b))
  have z:Eqv (rawAdd A (rawNeg B)) (natCode 0):=(eqv_iff _ _).mpr (e.trans (h.trans (natCode_correct 0).symm))
  change (A.pos+B.neg)+0=(A.neg+B.pos)+0 at z
  rw [Nat.add_zero,Nat.add_zero] at z
  exact (eqBridge A B (decode_encode a) (decode_encode b)).mp z

end Peanlib.SignedMagnitude
#print axioms Peanlib.SignedMagnitude.natAbsNegOfNatCF
#print axioms Peanlib.SignedMagnitude.natAbsMulCF
#print axioms Peanlib.SignedMagnitude.natAbsZeroCF
#print axioms Peanlib.SignedMagnitude.castLeAbsCF
#print axioms Peanlib.SignedMagnitude.addSubCancelCF
#print axioms Peanlib.SignedMagnitude.subZeroEqCF
