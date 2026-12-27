import Replay
import CleanSignedClasses
import SignedClassHost
import Mathlib.Algebra.Ring.Int.Defs
namespace Peanlib.CloudIntCancel
open Peanlib.SignedEncoding Peanlib.SignedClassHost Peanlib.CleanSignedClasses
set_option warn.classDefReducibility false
def zeroCF : Zero Int := ⟨Int.ofNat 0⟩
theorem cancel (a b c:Int) (hc:c≠0) (h:a*c=b*c) : a=b := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx : decode x=a := decode_encode a
 have hy : decode y=b := decode_encode b
 have hz : decode z=c := decode_encode c
 have n: ¬Eqv z (natCode 0) := by
  intro e
  have he := (eqv_iff _ _).mp e
  rw [hz,natCode_correct] at he
  exact hc he
 have e:Eqv (rawMul x z) (rawMul y z) := (eqv_iff _ _).mpr (by rw [rawMul_correct,rawMul_correct,hx,hy,hz]; exact h)
 have e2:Eqv x y := Replay.exportedNegative x.pos x.neg y.pos y.neg z.pos z.neg n e
 have h2:decode x=decode y := (eqv_iff _ _).mp e2
 rw [hx,hy] at h2
 exact h2
theorem exact : @IsCancelMulZero Int Int.instMul zeroCF where
 mul_left_cancel_of_ne_zero := by intro c hc a b h; change Int.mul c a=Int.mul c b at h; exact cancel a b c hc ((mulCommCF c a).symm.trans (h.trans (mulCommCF c b)))
 mul_right_cancel_of_ne_zero := by intro c hc a b h; exact cancel a b c hc h
theorem exactTorsion : @IsAddTorsionFree Int addMonoid where
 nsmul_right_injective := by
  intro n hn a b h
  change Int.mul (Int.ofNat n) a=Int.mul (Int.ofNat n) b at h
  have hz : (Int.ofNat n)≠0 := fun e=>hn (Int.ofNat.inj e)
  exact cancel a b (Int.ofNat n) hz ((mulCommCF (Int.ofNat n) a).symm.trans (h.trans (mulCommCF (Int.ofNat n) b)))
#print axioms exact
#print axioms exactTorsion
end Peanlib.CloudIntCancel
