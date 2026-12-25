import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem add_one_pos : ∀ {n : ENat}, ((0 : Nat) : ENat) < n + ((1 : Nat) : ENat) := by
  intro n
  cases n using ENat.recTopCoe
  · exact WithBot.LT.bot_lt _
  case coe n => exact (castLT 0 (n+1)).mpr ((Replay.arithmetic 0 n).2.mpr (Nat.zero_le n))
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.add_one_pos
