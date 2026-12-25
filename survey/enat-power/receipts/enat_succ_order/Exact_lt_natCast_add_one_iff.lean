import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem lt_natCast_add_one_iff : ∀ {m : ENat} {n : Nat}, m < (n : ENat) + ((1 : Nat) : ENat) ↔ m ≤ (n : ENat) := by
  intro m n
  cases m using ENat.recTopCoe
  · constructor <;> intro h <;> cases h
  case coe m => exact (castLT m (n+1)).trans ((Replay.arithmetic m n).2.trans (castLE m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.lt_natCast_add_one_iff
