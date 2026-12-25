import PowerBridge
import NatPowerCertificates
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem epow_zero : ∀ {x : ENat}, epow x ((0 : Nat) : ENat) = ((1 : Nat) : ENat) := by
  intro x
  cases x using ENat.recTopCoe
  · rfl
  case coe a => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_pow_zero.original a)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.epow_zero
