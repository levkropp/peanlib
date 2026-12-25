import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem natCast_add_one_le_iff : ∀ {m : Nat} {n : ENat}, (m : ENat) + ((1 : Nat) : ENat) ≤ n ↔ (m : ENat) < n := by
  intro m n
  cases n using ENat.recTopCoe
  · constructor
    · intro _; exact WithBot.LT.bot_lt _
    · intro _; exact WithBot.LE.bot_le _
  case coe n => exact (castLE (m+1) n).trans ((Replay.arithmetic m n).1.trans (castLT m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.natCast_add_one_le_iff
