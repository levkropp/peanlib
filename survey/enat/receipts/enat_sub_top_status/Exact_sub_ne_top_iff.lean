import Arithmetic
import SentinelBridge
import SentinelExtendedBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
open Peanlib.ENatExtendedBridge
theorem sub_ne_top_iff : type_of% @ENat.sub_ne_top_iff := by
  intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  constructor
  · intro h
    by_cases ha : code a = 0
    · by_cases hb : code b = 0
      · exact Or.inr ((topIff b).mp hb)
      · exact False.elim (h ((topIff _).mp (cert.mpr ⟨ha,hb⟩)))
    · exact Or.inl ((finiteIff a).mp ha)
  · intro h hz
    have p := cert.mp ((topIff _).mpr hz)
    exact h.elim (fun ha => ha ((topIff a).mp p.1)) (fun hb => p.2 ((topIff b).mpr hb))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.sub_ne_top_iff
