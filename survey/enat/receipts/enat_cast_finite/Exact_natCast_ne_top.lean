import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_ne_top : type_of% @ENat.natCast_ne_top := by
  intro a h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_ne_top
