import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem eq_top_of_pow : ∀ {a : ENat} (n : Nat), npow a n = (⊤ : ENat) → a = ⊤ := by
  intro a n h
  have c := Replay.arithmetic (code a) n (code (npow a n))
    (powTopNonzero a n) (powFinite a n) (powZero a n)
  exact (topIff a).mp (c.1.mp ((topIff _).mpr h)).1
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.eq_top_of_pow
