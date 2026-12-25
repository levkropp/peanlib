import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_lt_top : type_of% @ENat.natCast_lt_top := by
  intro a
  exact (finiteLt _).mp (Replay.arithmetic a).1
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_lt_top
