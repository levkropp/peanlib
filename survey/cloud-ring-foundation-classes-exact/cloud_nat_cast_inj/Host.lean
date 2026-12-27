import Replay
import CleanNatRing
import CleanIntRing
namespace Peanlib.CloudCharZero
open Peanlib.SignedEncoding
theorem exactNat : @CharZero Nat Peanlib.CleanNatRing.addWithOne where
 cast_injective := by
  intro a b h
  exact Replay.exportedNegative a b ((Nat.add_zero a).trans (h.trans (Nat.zero_add b).symm))
theorem exactInt : @CharZero Int Peanlib.CleanIntRing.addWithOne where
 cast_injective := by
  intro a b h
  change Int.ofNat a=Int.ofNat b at h
  have e:Eqv (natCode a) (natCode b) := (eqv_iff _ _).mpr (by rw [natCode_correct,natCode_correct]; exact h)
  exact Replay.exportedNegative a b e
#print axioms exactNat
#print axioms exactInt
end Peanlib.CloudCharZero
