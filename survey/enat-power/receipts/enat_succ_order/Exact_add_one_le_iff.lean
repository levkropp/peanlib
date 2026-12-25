import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem add_one_le_iff : ∀ {m n : ENat}, m ≠ ⊤ → (m + ((1 : Nat) : ENat) ≤ n ↔ m < n) := by
  intro m n h
  cases m using ENat.recTopCoe
  · exact False.elim (h rfl)
  case coe m =>
    cases n using ENat.recTopCoe
    · constructor
      · intro _; exact WithBot.LT.bot_lt _
      · intro _; exact WithBot.LE.bot_le _
    case coe n => exact (castLE (m+1) n).trans ((Replay.arithmetic m n).1.trans (castLT m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.add_one_le_iff
