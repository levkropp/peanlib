import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem natCast_toNat_le_self : type_of% @ENat.natCast_toNat_le_self := by
  intro a
  cases a using ENat.recTopCoe
  · exact WithBot.LE.bot_le _
  case coe a => exact (castCodeLE a a).mpr ((Replay.arithmetic a a).mpr (Nat.le_refl a))
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.natCast_toNat_le_self
