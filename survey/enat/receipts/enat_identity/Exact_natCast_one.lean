import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_one : ((1 : Nat) : ENat) = ((1 : Nat) : ENat) := by
  exact injectCode (Replay.arithmetic 2)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_one
