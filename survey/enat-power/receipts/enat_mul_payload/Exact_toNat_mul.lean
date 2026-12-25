import Arithmetic
import PowerBridge
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem toNat_mul : ∀ a b : ENat, ENat.toNat (emul a b) = Nat.mul (ENat.toNat a) (ENat.toNat b) := by
  intro a b
  cases a using ENat.recTopCoe
  · cases b using ENat.recTopCoe
    · exact (Replay.arithmetic 0 0).2.2.symm
    case coe b =>
      cases b with
      | zero => exact (Replay.arithmetic 0 0).2.2.symm
      | succ b => exact (Replay.arithmetic 0 b.succ).2.2.symm
  case coe a =>
    cases b using ENat.recTopCoe
    · cases a with
      | zero => exact (Replay.arithmetic 0 0).2.1.symm
      | succ a => exact (Replay.arithmetic a.succ 0).2.1.symm
    case coe b => exact (Replay.arithmetic a b).1
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.toNat_mul
