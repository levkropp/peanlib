import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_add : type_of% @ENat.natCast_add := by
  intro a b
  exact injectCode (Replay.arithmetic a b)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_add
