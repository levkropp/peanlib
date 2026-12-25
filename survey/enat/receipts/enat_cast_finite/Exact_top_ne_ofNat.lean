import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem top_ne_ofNat : type_of% @ENat.top_ne_ofNat := by
  intro a _ h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h.symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_ne_ofNat
