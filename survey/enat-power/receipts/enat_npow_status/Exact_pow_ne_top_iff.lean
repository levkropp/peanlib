import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem pow_ne_top_iff : ∀ {a : ENat} {n : Nat}, npow a n ≠ (⊤ : ENat) ↔ a ≠ ⊤ ∨ n = 0 := by
  intro a n
  have c := Replay.arithmetic (code a) n (code (npow a n))
    (powTopNonzero a n) (powFinite a n) (powZero a n)
  constructor
  · intro h
    by_cases ha : code a = 0
    · by_cases hn : n = 0
      · exact Or.inr hn
      · exact False.elim (h ((topIff _).mp (c.1.mpr ⟨ha,hn⟩)))
    · exact Or.inl ((finiteIff a).mp ha)
  · intro h hz
    have p := c.1.mp ((topIff _).mpr hz)
    exact h.elim (fun ha => ha ((topIff a).mp p.1)) (fun hn => p.2 hn)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.pow_ne_top_iff
