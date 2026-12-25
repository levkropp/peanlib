import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_le_natCast : type_of% @ENat.natCast_le_natCast := by
  intro a b
  exact (castCodeLE a b).trans (Replay.arithmetic a b)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_le_natCast
