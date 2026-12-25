import PowerBridge
import NatPowerCertificates
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem zero_epow : ∀ {y : ENat}, y ≠ ((0 : Nat) : ENat) → epow ((0 : Nat) : ENat) y = ((0 : Nat) : ENat) := by
  intro y hy
  cases y using ENat.recTopCoe
  · rfl
  case coe n =>
    cases n with
    | zero => exact False.elim (hy rfl)
    | succ n => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_zero_pow.original n)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.zero_epow
