import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem ofNat_ne_top : type_of% @ENat.ofNat_ne_top := by
  intro a _ h
  exact (Replay.arithmetic a).1 ((topIff _).mpr h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.ofNat_ne_top
