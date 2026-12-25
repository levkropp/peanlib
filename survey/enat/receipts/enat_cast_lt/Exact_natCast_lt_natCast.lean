import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_lt_natCast : type_of% @ENat.natCast_lt_natCast := by
  intro a b
  exact (castCodeLT a b).trans (Replay.arithmetic a b)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_lt_natCast
