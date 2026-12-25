import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem toNat_add : type_of% @ENat.toNat_add := by
  intro m n hm hn
  cases m using ENat.recTopCoe
  · exact False.elim (hm rfl)
  case coe m =>
    cases n using ENat.recTopCoe
    · exact False.elim (hn rfl)
    case coe n => exact Replay.arithmetic m n
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.toNat_add
