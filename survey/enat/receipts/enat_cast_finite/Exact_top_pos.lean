import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem top_pos : ((0 : Nat) : ENat) < (⊤ : ENat) := by
  exact (finiteLt _).mp (Replay.arithmetic 0).1
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_pos
