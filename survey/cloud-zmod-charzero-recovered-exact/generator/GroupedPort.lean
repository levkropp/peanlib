import Replay
import CleanIntRing
import Mathlib.Data.ZMod.Basic
namespace Peanlib.CloudZModCharZero
open Peanlib.SignedEncoding
theorem charZero : @CharZero (ZMod 0) Peanlib.CleanIntRing.addWithOne := by
  constructor
  intro a b h
  change Int.ofNat a=Int.ofNat b at h
  have e:Eqv (natCode a) (natCode b) := (eqv_iff _ _).mpr (by rw [natCode_correct,natCode_correct]; exact h)
  exact Replay.exportedNegative a b e
end Peanlib.CloudZModCharZero
#print axioms Peanlib.CloudZModCharZero.charZero
