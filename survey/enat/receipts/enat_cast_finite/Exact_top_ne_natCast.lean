import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem top_ne_natCast : type_of% @ENat.top_ne_natCast := by
  intro a h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h.symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_ne_natCast
