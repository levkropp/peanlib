import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem toNat_sub : type_of% @ENat.toNat_sub := by
  intro n hn m
  cases n using ENat.recTopCoe
  · exact False.elim (hn rfl)
  case coe n =>
    cases m using ENat.recTopCoe
    · exact (Replay.arithmetic n (0-n) (zeroSubGraph n)).symm
    · rfl
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.toNat_sub
