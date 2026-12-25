import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_le_of_le_natCast : type_of% @ENat.toNat_le_of_le_natCast := by
  intro m n h
  cases m using ENat.recTopCoe
  · cases h
  case coe m => exact (Replay.arithmetic m n).mp ((castCodeLE m n).mp h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_le_of_le_natCast
