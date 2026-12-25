import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_inj : type_of% @ENat.natCast_inj := by
  intro a b
  constructor
  · intro h; exact (Replay.arithmetic a b).mp (congrArg code h)
  · intro h; exact injectCode ((Replay.arithmetic a b).mpr h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_inj
