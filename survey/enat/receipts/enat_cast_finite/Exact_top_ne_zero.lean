import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem top_ne_zero : (⊤ : ENat) ≠ ((0 : Nat) : ENat) := by
  intro h
  exact (Replay.arithmetic 0).1 ((topIff _).mpr h.symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_ne_zero
