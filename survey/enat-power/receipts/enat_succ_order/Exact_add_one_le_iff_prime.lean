import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem add_one_le_iff_prime : ∀ {m n : ENat}, n ≠ ⊤ → (m + ((1 : Nat) : ENat) ≤ n ↔ m < n) := by
  intro m n h
  cases n using ENat.recTopCoe
  · exact False.elim (h rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · constructor <;> intro h <;> cases h
    case coe m => exact (castLE (m+1) n).trans ((Replay.arithmetic m n).1.trans (castLT m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.add_one_le_iff_prime
