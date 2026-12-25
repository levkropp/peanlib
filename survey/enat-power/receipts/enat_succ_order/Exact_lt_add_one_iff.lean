import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem lt_add_one_iff : ∀ {m n : ENat}, n ≠ ⊤ → (m < n + ((1 : Nat) : ENat) ↔ m ≤ n) := by
  intro m n h
  cases n using ENat.recTopCoe
  · exact False.elim (h rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · constructor <;> intro h <;> cases h
    case coe m => exact (castLT m (n+1)).trans ((Replay.arithmetic m n).2.trans (castLE m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.lt_add_one_iff
