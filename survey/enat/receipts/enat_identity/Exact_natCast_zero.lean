import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_zero : ((0 : Nat) : ENat) = ((0 : Nat) : ENat) := by
  exact injectCode (Replay.arithmetic 1)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_zero
