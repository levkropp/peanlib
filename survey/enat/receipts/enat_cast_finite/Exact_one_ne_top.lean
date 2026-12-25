import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem one_ne_top : ((1 : Nat) : ENat) ≠ (⊤ : ENat) := by
  intro h
  exact (Replay.arithmetic 1).1 ((topIff _).mpr h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.one_ne_top
