import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem add_one_le_natCast_iff : ∀ {m : ENat} {n : Nat}, m + ((1 : Nat) : ENat) ≤ (n : ENat) ↔ m < (n : ENat) := by
  intro m n
  cases m using ENat.recTopCoe
  · constructor <;> intro h <;> cases h
  case coe m => exact (castLE (m+1) n).trans ((Replay.arithmetic m n).1.trans (castLT m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.add_one_le_natCast_iff
