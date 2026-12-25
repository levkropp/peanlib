import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem pow_eq_top_iff : ∀ {a : ENat} {n : Nat}, npow a n = (⊤ : ENat) ↔ a = ⊤ ∧ n ≠ 0 := by
  intro a n
  have c := Replay.arithmetic (code a) n (code (npow a n))
    (powTopNonzero a n) (powFinite a n) (powZero a n)
  exact ⟨fun h => ⟨(topIff a).mp (c.1.mp ((topIff _).mpr h)).1, (c.1.mp ((topIff _).mpr h)).2⟩,
    fun h => (topIff _).mp (c.1.mpr ⟨(topIff a).mpr h.1,h.2⟩)⟩
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.pow_eq_top_iff
