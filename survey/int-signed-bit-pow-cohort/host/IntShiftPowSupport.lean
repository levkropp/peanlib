import IntShiftSupport
namespace Peanlib.SignedBits
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
def ShiftRingCert:Prop := ∀ a p:Nat,
    ¬(2*(a*p)=a*(p*2) → a+(p+0)=p+(a+0) → False)

theorem ringMulCF (H:ShiftRingCert) (a p:Nat) : 2*(a*p)=a*(p*2) :=
  Decidable.byContradiction (fun no=>H a p (fun e _=>no e))
theorem ringAddCF (H:ShiftRingCert) (a p:Nat) : a+(p+0)=p+(a+0) :=
  Decidable.byContradiction (fun no=>H a p (fun _ e=>no e))

theorem natShiftPowCF (H:ShiftRingCert) (a n:Nat) : a<<<n=a*Nat.pow 2 n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih =>
    rw [natShiftSuccCF,ih]
    exact ringMulCF H a (Nat.pow 2 n)

theorem signedShiftPowCF (H:ShiftRingCert) (a:Int) (n:Nat) :
    a<<<(n:Int)=a*Int.ofNat (Nat.pow 2 n) := by
  cases a with
  | ofNat a =>
    change Int.ofNat (Nat.shiftLeft' false a n)=Int.ofNat (a*Nat.pow 2 n)
    exact congrArg Int.ofNat ((natShiftFalseCF a n).trans (natShiftPowCF H a n))
  | negSucc a =>
    change -(Int.ofNat (Nat.shiftLeft' true a n+1))= -(Int.ofNat ((a+1)*Nat.pow 2 n))
    exact congrArg (fun p:Nat=>-(p:Int)) ((natShiftTrueCF a n).trans (natShiftPowCF H (a+1) n))

theorem bitValPACF (H:ShiftRingCert) (b:Bool) (a:Int) : Int.bit b a=2*a+cond b 1 0 := by
  cases b with
  | false =>
    let C:=encode (2*a)
    have E:Eqv C (rawAdd C (natCode 0)) := ringAddCF H C.pos C.neg
    change 2*a=2*a+0
    exact (decode_encode _).symm.trans (((eqv_iff _ _).mp E).trans (add_correct _ _ (decode_encode _) (natCode_correct 0)))
  | true => rfl

theorem oneShiftPowCF (H:ShiftRingCert) (n:Nat) : (1:Int)<<<(n:Int)=Int.ofNat (Nat.pow 2 n) := by
  rw [signedShiftPowCF H]
  change Int.ofNat (1*Nat.pow 2 n)=_
  exact congrArg Int.ofNat (Nat.one_mul _)
end Peanlib.SignedBits
#print axioms Peanlib.SignedBits.ringMulCF
#print axioms Peanlib.SignedBits.ringAddCF
#print axioms Peanlib.SignedBits.natShiftPowCF
#print axioms Peanlib.SignedBits.signedShiftPowCF
#print axioms Peanlib.SignedBits.bitValPACF
#print axioms Peanlib.SignedBits.oneShiftPowCF
#print axioms Nat.pow
