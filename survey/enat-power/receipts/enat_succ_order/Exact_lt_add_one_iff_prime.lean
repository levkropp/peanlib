import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem lt_add_one_iff_prime : ∀ {m n : ENat}, m ≠ ⊤ → (m < n + ((1 : Nat) : ENat) ↔ m ≤ n) := by
  intro m n h
  cases m using ENat.recTopCoe
  · exact False.elim (h rfl)
  case coe m =>
    cases n using ENat.recTopCoe
    · constructor
      · intro _; exact WithBot.LE.bot_le _
      · intro _; exact WithBot.LT.bot_lt _
    case coe n => exact (castLT m (n+1)).trans ((Replay.arithmetic m n).2.trans (castLE m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.lt_add_one_iff_prime
