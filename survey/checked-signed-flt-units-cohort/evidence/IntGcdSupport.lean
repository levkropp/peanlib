import AbsDvdSupport
namespace Peanlib.SignedMagnitude
open Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr
theorem dvdMagnitudeCF (a b:Int) : a∣b ↔ a.natAbs∣b.natAbs := by
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q.natAbs,(congrArg Int.natAbs e).trans (natAbsMulCF a q)⟩
  · rintro ⟨q,e⟩
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact ⟨(q:Int),congrArg Int.ofNat e⟩
      | negSucc b =>
        refine ⟨-(q:Int),?_⟩
        let A:=natCode a;let Q:=rawNeg (natCode q)
        have H := mul_correct A Q (natCode_correct a) (neg_correct _ (natCode_correct q))
        refine (Peanis.Analysis.Difference.neg b).symm.trans (((eqv_iff (rawNeg (natCode (b+1))) _).mp ?_).trans H)
        change 0+(0*0+a*q)=(b+1)+(a*0+0*q)
        simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_zero]
        exact e.symm
    | negSucc a =>
      cases b with
      | ofNat b =>
        refine ⟨-(q:Int),?_⟩
        let A:=rawNeg (natCode (a+1));let Q:=rawNeg (natCode q)
        have H:=mul_correct A Q (Peanis.Analysis.Difference.neg a) (neg_correct _ (natCode_correct q))
        refine (natCode_correct b).symm.trans (((eqv_iff _ _).mp ?_).trans H)
        change b+((a+1)*0+0*q)=0+(0*0+(a+1)*q)
        simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.zero_add]
        exact e
      | negSucc b =>
        refine ⟨(q:Int),?_⟩
        let A:=rawNeg (natCode (a+1));let Q:=natCode q
        have H:=mul_correct A Q (Peanis.Analysis.Difference.neg a) (natCode_correct q)
        refine (Peanis.Analysis.Difference.neg b).symm.trans (((eqv_iff (rawNeg (natCode (b+1))) _).mp ?_).trans H)
        change 0+((a+1)*q+0*0)=(b+1)+(0*q+(a+1)*0)
        simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_zero]
        exact e.symm
open Peanlib.Compare
def SignedModN (m:Nat) (a b:Int) : Prop :=
  let A:=(encode a).pos+(encode b).neg
  let B:=(encode a).neg+(encode b).pos
  ¬∀ u:Nat, (¬∀ v:Nat,A+m*u=B+m*v→False)→False

theorem modMagnitudeCF (m a b:Int) : SignedModN m.natAbs a b ↔ Int.ModEq m a b := by
  let A:=(encode a).pos+(encode b).neg
  let B:=(encode a).neg+(encode b).pos
  refine (nModEqIff m.natAbs A B).trans ((show A%m.natAbs=B%m.natAbs ↔ natCongr m.natAbs (encode a) (encode b) from ?_).trans (modEqOrdinary _ _ _))
  constructor
  · intro e
    exact ⟨A/m.natAbs,B/m.natAbs,writeBalanced e⟩
  · rintro ⟨u,v,e⟩
    exact readBalanced e
theorem signedModPairCF (m n a b:Int) :
    (¬(SignedModN m.natAbs a b → SignedModN n.natAbs a b→False)) ↔ Int.ModEq m a b ∧ Int.ModEq n a b := by
  constructor
  · intro h
    exact ⟨stableModEq m a b (fun no=>h (fun p _=>no ((modMagnitudeCF _ _ _).mp p))),
      stableModEq n a b (fun no=>h (fun _ q=>no ((modMagnitudeCF _ _ _).mp q)))⟩
  · intro h no
    exact no ((modMagnitudeCF _ _ _).mpr h.1) ((modMagnitudeCF _ _ _).mpr h.2)
end Peanlib.SignedMagnitude
#print axioms Peanlib.SignedMagnitude.dvdMagnitudeCF

#print axioms Peanlib.SignedMagnitude.modMagnitudeCF

#print axioms Peanlib.SignedMagnitude.signedModPairCF
