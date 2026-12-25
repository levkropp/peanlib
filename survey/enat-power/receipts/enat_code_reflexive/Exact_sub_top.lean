import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem sub_top : ∀ a : ENat, a - ⊤ = ((0 : Nat) : ENat) := by
  intro a
  cases a using ENat.recTopCoe <;> exact injectCode (Replay.arithmetic 1)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.sub_top
