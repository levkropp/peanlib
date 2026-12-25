import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem one_lt_top : ((1 : Nat) : ENat) < (⊤ : ENat) := by
  exact (finiteLt _).mp (Replay.arithmetic 1).1
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.one_lt_top
