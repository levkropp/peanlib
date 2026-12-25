import PowerBridge
import NatPowerCertificates
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem epow_one : ∀ {x : ENat}, epow x ((1 : Nat) : ENat) = x := by
  intro x
  cases x using ENat.recTopCoe
  · rfl
  case coe a => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_pow_one.original a)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.epow_one
