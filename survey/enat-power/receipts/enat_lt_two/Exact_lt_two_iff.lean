import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem lt_two_iff : ∀ {n : ENat}, n < ((2 : Nat) : ENat) ↔ n ≤ ((1 : Nat) : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · constructor <;> intro h <;> cases h
  case coe n => exact (castLT n 2).trans ((Replay.arithmetic n).trans (castLE n 1).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.lt_two_iff
