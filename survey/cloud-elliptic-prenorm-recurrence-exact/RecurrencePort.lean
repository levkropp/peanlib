import CleanRec
import Replay
import OddHalfReplay
namespace Peanlib.EDSRec
open Peanlib.Compare
local instance (priority:=10000) localEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec

theorem evenHalfPA (n:Nat)(he:Even n) : 2*(n/2)=n := by
  obtain ⟨k,hk⟩:=he
  exact Replay.exportedNegative n (fun no=>no k hk) (n/2) ((ndivIff _ _ _).mpr rfl)

theorem halfTwicePA (m:Nat): (2*m)/2=m :=
  Nat.eq_of_mul_eq_mul_left (by decide) (evenHalfPA (2*m) ⟨m,Nat.two_mul m⟩)

theorem halfOddPA (m:Nat): (2*m+1)/2=m := by
  have h:=OddHalfReplay.exportedNegative (2*m+1) (fun no=>no m rfl) ((2*m+1)/2) ((ndivIff _ _ _).mpr rfl)
  exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj h)

theorem notEvenOddPA (m:Nat): ¬ Even (2*m+1) := by
  intro h
  have e:=evenHalfPA (2*m+1) h
  rw [halfOddPA] at e
  exact (Nat.ne_of_lt (Nat.lt_succ_self (2*m))) e

variable {R:Type u} [CommRing R] (b c d:R)

theorem exactEven (m:Nat) : preNormCF b c d (2*(m+3)) =
    preNormCF b c d (m+2)^2 * preNormCF b c d (m+3) * preNormCF b c d (m+5) -
      preNormCF b c d (m+1) * preNormCF b c d (m+3) * preNormCF b c d (m+4)^2 := by
  rw [show 2*(m+3)=2*m+1+5 by rfl, fixStep, stepCF.eq_6, dif_neg (notEvenOddPA m)]
  change preNormCF b c d ((2*m+1)/2+2)^2 * preNormCF b c d ((2*m+1)/2+3) * preNormCF b c d ((2*m+1)/2+5) -
      preNormCF b c d ((2*m+1)/2+1) * preNormCF b c d ((2*m+1)/2+3) * preNormCF b c d ((2*m+1)/2+4)^2 = _
  rw [halfOddPA]

theorem exactOdd (m:Nat) : preNormCF b c d (2*(m+2)+1) =
    preNormCF b c d (m+4) * preNormCF b c d (m+2)^3 * (if Even m then b else 1) -
      preNormCF b c d (m+1) * preNormCF b c d (m+3)^3 * (if Even m then 1 else b) := by
  rw [show 2*(m+2)+1=2*m+5 by rfl, fixStep,stepCF.eq_6,dif_pos (show Even (2*m) from ⟨m,Nat.two_mul m⟩),halfTwicePA]

#print axioms evenHalfPA
#print axioms halfTwicePA
#print axioms halfOddPA
#print axioms notEvenOddPA
#print axioms exactEven
#print axioms exactOdd
end Peanlib.EDSRec
