import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem top_pow : ∀ {n : Nat}, n ≠ 0 → npow (⊤ : ENat) n = (⊤ : ENat) := by
  intro n hn
  have c := Replay.arithmetic (code ⊤) n (code (npow ⊤ n))
    (powTopNonzero ⊤ n) (powFinite ⊤ n) (powZero ⊤ n)
  exact (topIff _).mp (c.1.mpr ⟨rfl,hn⟩)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.top_pow
