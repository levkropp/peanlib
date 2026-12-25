import Arithmetic
import SentinelBridge
namespace Peanlib.ENatExact
open Peanlib.ENatBridge
theorem toNat_le_toNat : type_of% @ENat.toNat_le_toNat := by
  intro m n h hn
  cases n using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · cases h
    case coe m => exact (Replay.arithmetic m n).mp ((castCodeLE m n).mp h)
end Peanlib.ENatExact
#print axioms Peanlib.ENatExact.toNat_le_toNat
