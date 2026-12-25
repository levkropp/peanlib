import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem top_ne_one : (⊤ : ENat) ≠ ((1 : Nat) : ENat) := by
  intro h
  exact (Replay.arithmetic 1).1 ((topIff _).mpr h.symm)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.top_ne_one
