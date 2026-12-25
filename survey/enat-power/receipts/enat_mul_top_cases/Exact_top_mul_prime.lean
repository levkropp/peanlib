import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem top_mul_prime : ∀ {m : ENat}, emul ⊤ m = zeroOrTop m := by
  intro m
  have c := Replay.arithmetic (code m) (code (emul ⊤ m)) (topMulZero m) (topMulNonzero m)
  by_cases h : code m = 1
  · have h' : m = ((0 : Nat) : ENat) := injectCode h
    rw [zeroOrTop, if_pos h']
    exact injectCode (c.2.mpr h)
  · have h' : m ≠ ((0 : Nat) : ENat) := fun e => h (congrArg code e)
    rw [zeroOrTop, if_neg h']
    exact (topIff _).mp (c.1.mpr h)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.top_mul_prime
