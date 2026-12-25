import PowerBridge
import NatPowerCertificates
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem one_epow : ∀ {y : ENat}, epow ((1 : Nat) : ENat) y = ((1 : Nat) : ENat) := by
  intro y
  cases y using ENat.recTopCoe
  · rfl
  case coe n => exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_one_pow.original n)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.one_epow
