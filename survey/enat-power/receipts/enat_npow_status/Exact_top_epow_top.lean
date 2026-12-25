import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem top_epow_top : epow (⊤ : ENat) (⊤ : ENat) = (⊤ : ENat) := by
  have c := Replay.arithmetic (code ⊤) 1 (code (npow ⊤ 1))
    (powTopNonzero ⊤ 1) (powFinite ⊤ 1) (powZero ⊤ 1)
  exact (topIff _).mp (c.1.mpr ⟨rfl,Nat.noConfusion⟩)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.top_epow_top
