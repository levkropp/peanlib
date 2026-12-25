import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_sub : type_of% @ENat.natCast_sub := by
  intro a b
  exact injectCode (Replay.arithmetic (Nat.succ (a-b)))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_sub
