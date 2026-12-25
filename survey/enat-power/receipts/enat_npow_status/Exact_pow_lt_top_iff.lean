import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem pow_lt_top_iff : ∀ {a : ENat} {n : Nat}, npow a n < (⊤ : ENat) ↔ a < ⊤ ∨ n = 0 := by
  intro a n
  have c := Replay.arithmetic (code a) n (code (npow a n))
    (powTopNonzero a n) (powFinite a n) (powZero a n)
  constructor
  · intro h
    have hz := (finiteLt _).mpr h
    by_cases ha : code a = 0
    · by_cases hn : n = 0
      · exact Or.inr hn
      · exact False.elim (hz (c.1.mpr ⟨ha,hn⟩))
    · exact Or.inl ((finiteLt a).mp ha)
  · intro h
    apply (finiteLt _).mp
    intro hz
    have p := c.1.mp hz
    exact h.elim (fun ha => ((finiteLt a).mpr ha) p.1) (fun hn => p.2 hn)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.pow_lt_top_iff
