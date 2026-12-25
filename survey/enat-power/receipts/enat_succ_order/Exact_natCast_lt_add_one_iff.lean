import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem natCast_lt_add_one_iff : ∀ {m : Nat} {n : ENat}, (m : ENat) < n + ((1 : Nat) : ENat) ↔ (m : ENat) ≤ n := by
  intro m n
  cases n using ENat.recTopCoe
  · constructor
    · intro _; exact WithBot.LE.bot_le _
    · intro _; exact WithBot.LT.bot_lt _
  case coe n => exact (castLT m (n+1)).trans ((Replay.arithmetic m n).2.trans (castLE m n).symm)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.natCast_lt_add_one_iff
