import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem add_eq_top : type_of% @ENat.add_eq_top := by
  intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a+b))
    (addZeroCode a b) (addZeroCodeR a b) (addFiniteCode a b)
  constructor
  · intro h
    by_cases ha : code a = 0
    · exact Or.inl ((topIff a).mp ha)
    by_cases hb : code b = 0
    · exact Or.inr ((topIff b).mp hb)
    exact False.elim ((cert.mpr ⟨ha,hb⟩) ((topIff _).mpr h))
  · intro h
    by_cases hz : code (a+b) = 0
    · exact (topIff _).mp hz
    have hf := cert.mp hz
    exact False.elim (h.elim (fun ha => hf.1 ((topIff a).mpr ha))
      (fun hb => hf.2 ((topIff b).mpr hb)))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.add_eq_top
