import PowerBridge
import NatPowerCertificates
namespace Peanlib.ENatPowerExact
open Peanlib.ENatBridge Peanlib.ENatPowerBridge
theorem zero_epow_top : epow ((0 : Nat) : ENat) (⊤ : ENat) = ((0 : Nat) : ENat) := by
  exact congrArg (fun n : Nat => (n : ENat)) (Peanlib.Checked.norm_zero_pow.original 0)
end Peanlib.ENatPowerExact
#print axioms Peanlib.ENatPowerExact.zero_epow_top
