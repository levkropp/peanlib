import Arithmetic
import SentinelBridge
import SentinelExtendedBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
open Peanlib.ENatExtendedBridge
theorem sub_eq_top_iff : type_of% @ENat.sub_eq_top_iff := by
  intro a b
  have cert := Replay.arithmetic (code a) (code b) (code (a-b))
    (subTopResult a b) (subFiniteResult a b) (subRightTopResult a b)
  constructor
  · intro h
    have p := cert.mp ((topIff _).mpr h)
    exact ⟨(topIff a).mp p.1, (finiteIff b).mp p.2⟩
  · intro h
    exact (topIff _).mp (cert.mpr ⟨(topIff a).mpr h.1,(finiteIff b).mpr h.2⟩)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.sub_eq_top_iff
