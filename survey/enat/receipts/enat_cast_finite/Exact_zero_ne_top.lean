import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem zero_ne_top : ((0 : Nat) : ENat) ≠ (⊤ : ENat) := by
  intro h
  exact (Replay.arithmetic 0).1 ((topIff _).mpr h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.zero_ne_top
